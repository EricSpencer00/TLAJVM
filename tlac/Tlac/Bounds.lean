import Tlac.Correct
/-!
# A verified overflow check

Interval arithmetic over a box of variable bounds. `Act.safe` is a Boolean function, so a generated
module discharges "this program never overflows on reachable states" by evaluation.
-/
namespace Tlac
open C

/-- `(slot index, lower, upper)` for integer variables. -/
abbrev Bounds := List (Nat × Int × Int)

def InBounds (b : Bounds) (s : St) : Prop := ∀ x ∈ b, x.2.1 ≤ s .int x.1 ∧ s .int x.1 ≤ x.2.2

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

/-- Interval enclosing an integer expression, provided every intermediate result fits `int64_t`.
Conditions of `IF` are not used to refine bounds. -/
def Expr.range (b : Bounds) : {τ : Ty} → Expr τ → Option (Int × Int)
  | _, .int z => some (z, z)
  | _, .var .int n => (b.find? (·.1 == n)).map (·.2)
  | _, .add x y => match x.range b, y.range b with
    | some (l, h), some (l', h') => some (l + l', h + h')
    | _, _ => none
  | _, .sub x y => match x.range b, y.range b with
    | some (l, h), some (l', h') => some (l - h', h - l')
    | _, _ => none
  | _, .mul x y => match x.range b, y.range b with
    | some (l, h), some (l', h') =>
      some (min4 (l * l') (l * h') (h * l') (h * h'), max4 (l * l') (l * h') (h * l') (h * h'))
    | _, _ => none
  | _, .div x k => (x.range b).map fun (l, h) => (l / ((k : Int) + 1), h / ((k : Int) + 1))
  | _, .mod _ k => some (0, k)
  | _, .ite (τ := .int) _ x y => match x.range b, y.range b with
    | some (l, h), some (l', h') => some (min l l', max h h')
    | _, _ => none
  | _, _ => none

theorem mul_corner {l h x : Int} (y : Int) (h1 : l ≤ x) (h2 : x ≤ h) :
    min (l * y) (h * y) ≤ x * y ∧ x * y ≤ max (l * y) (h * y) := by
  rcases Int.le_total 0 y with hy | hy
  · have := Int.mul_le_mul_of_nonneg_right h1 hy
    have := Int.mul_le_mul_of_nonneg_right h2 hy
    omega
  · have := Int.mul_le_mul_of_nonpos_right h1 hy
    have := Int.mul_le_mul_of_nonpos_right h2 hy
    omega

theorem mul_bounds {l h l' h' x y : Int} (a : l ≤ x) (b : x ≤ h) (c : l' ≤ y) (d : y ≤ h') :
    min4 (l * l') (l * h') (h * l') (h * h') ≤ x * y ∧
    x * y ≤ max4 (l * l') (l * h') (h * l') (h * h') := by
  have h1 := mul_corner y a b
  have h2 := mul_corner l c d
  have h3 := mul_corner h c d
  simp only [Int.mul_comm _ l, Int.mul_comm _ h] at h2 h3
  unfold min4 max4
  omega

theorem Expr.range_sound {b : Bounds} {s : St} (hb : InBounds b s) :
    ∀ {τ : Ty} (e : Expr τ) (ht : τ = .int) (r : Int × Int), e.range b = some r →
      r.1 ≤ (ht ▸ e.eval s : Ty.int.denote) ∧ (ht ▸ e.eval s : Ty.int.denote) ≤ r.2 := by
  intro τ e
  induction e with
  | int z => rintro - r h; simp only [range, Option.some.injEq] at h; subst h; exact ⟨Int.le_refl _, Int.le_refl _⟩
  | var τ n =>
    rintro rfl r h
    simp only [range, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    have h1 := hb x (List.mem_of_find?_eq_some hx)
    have h2 : x.1 = n := by simpa using List.find?_some hx
    subst h2; exact h1
  | add x y ihx ihy | sub x y ihx ihy =>
    rintro - r h
    simp only [range] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i l h' l' h'' e1 e2
    obtain ⟨a1, a2⟩ : l ≤ (x.eval s : Int) ∧ (x.eval s : Int) ≤ h' := ihx rfl _ e1
    obtain ⟨b1, b2⟩ : l' ≤ (y.eval s : Int) ∧ (y.eval s : Int) ≤ h'' := ihy rfl _ e2
    subst h
    constructor
    · first
      | exact Int.add_le_add a1 b1
      | exact Int.sub_le_sub a1 b2
    · first
      | exact Int.add_le_add a2 b2
      | exact Int.sub_le_sub a2 b1
  | mul x y ihx ihy =>
    rintro - r h
    simp only [range] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i l h' l' h'' e1 e2
    have a := ihx rfl _ e1
    have b := ihy rfl _ e2
    subst h; exact mul_bounds a.1 a.2 b.1 b.2
  | div x k ihx =>
    rintro - r h
    simp only [range, Option.map_eq_some_iff] at h
    obtain ⟨⟨l, h'⟩, e1, rfl⟩ := h
    have a := ihx rfl _ e1
    exact ⟨Int.ediv_le_ediv (by omega) a.1, Int.ediv_le_ediv (by omega) a.2⟩
  | mod x k _ =>
    rintro - r h
    simp only [range, Option.some.injEq] at h
    subst h
    have h1 := Int.emod_nonneg (x.eval s : Int) (b := (k : Int) + 1) (by omega)
    have h2 := Int.emod_lt_of_pos (x.eval s : Int) (b := (k : Int) + 1) (by omega)
    exact ⟨h1, Int.le_of_lt_add_one h2⟩
  | @ite τ c x y _ ihx ihy =>
    rintro rfl r h
    simp only [range] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i l h' l' h'' e1 e2
    obtain ⟨a1, a2⟩ : l ≤ (x.eval s : Int) ∧ (x.eval s : Int) ≤ h' := ihx rfl _ e1
    obtain ⟨b1, b2⟩ : l' ≤ (y.eval s : Int) ∧ (y.eval s : Int) ≤ h'' := ihy rfl _ e2
    subst h
    have key : ∀ u w v : Int, l ≤ u → u ≤ h' → l' ≤ w → w ≤ h'' → (v = u ∨ v = w) →
        min l l' ≤ v ∧ v ≤ max h' h'' := by
      rintro u w v _ _ _ _ (rfl | rfl) <;> omega
    refine key _ _ _ a1 a2 b1 b2 ?_
    show (if c.eval s = true then _ else _) = _ ∨ (if c.eval s = true then _ else _) = _
    cases c.eval s
    · exact .inr rfl
    · exact .inl rfl
  | bool | str | eq | lt | le | not | and | or => intro ht; cases ht

def fits (r : Option (Int × Int)) : Bool := match r with
  | some (l, h) => decide (InRange l) && decide (InRange h)
  | none => false

/-- Every arithmetic subexpression stays within `int64_t`. -/
def Expr.safe (b : Bounds) : {τ : Ty} → Expr τ → Bool
  | _, .add x y => x.safe b && y.safe b && fits ((Expr.add x y).range b)
  | _, .sub x y => x.safe b && y.safe b && fits ((Expr.sub x y).range b)
  | _, .mul x y => x.safe b && y.safe b && fits ((Expr.mul x y).range b)
  | _, .div x _ | _, .mod x _ | _, .not x => x.safe b
  | _, .lt x y | _, .le x y | _, .and x y | _, .or x y => x.safe b && y.safe b
  | _, .eq x y => x.safe b && y.safe b
  | _, .ite c x y => c.safe b && x.safe b && y.safe b
  | _, .int _ | _, .bool _ | _, .str _ | _, .var _ _ => true

def Act.safe (b : Bounds) (a : Act) : Bool := a.guard.safe b && a.upds.all (·.rhs.safe b)

theorem fits_sound {b s} (hb : InBounds b s) (e : Expr .int) (h : fits (e.range b) = true) :
    InRange (e.eval s) := by
  unfold fits at h
  split at h
  · rename_i l h' he
    obtain ⟨a1, a2⟩ : l ≤ (e.eval s : Int) ∧ (e.eval s : Int) ≤ h' := e.range_sound hb rfl _ he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Int.le_trans h.1.1 a1, Int.le_trans a2 h.2.2⟩
  · cases h

theorem Expr.safe_sound {b s} (hb : InBounds b s) {τ : Ty} (e : Expr τ) (h : e.safe b = true) :
    e.overflows s = false := by
  induction e with
  | int | bool | str | var => rfl
  | add x y ihx ihy | sub x y ihx ihy | mul x y ihx ihy =>
    simp only [safe, Bool.and_eq_true] at h
    have := fits_sound hb _ h.2
    simp only [Expr.eval] at this
    simp [overflows, ihx h.1.1, ihy h.1.2, this]
  | div x _ ih | mod x _ ih | not x ih => exact ih h
  | lt x y ihx ihy | le x y ihx ihy | and x y ihx ihy | or x y ihx ihy | eq x y ihx ihy =>
    simp only [safe, Bool.and_eq_true] at h
    simp [overflows, ihx h.1, ihy h.2]
  | ite c x y ihc ihx ihy =>
    simp only [safe, Bool.and_eq_true] at h
    simp [overflows, ihc h.1.1, ihx h.1.2, ihy h.2]

theorem Act.safe_sound {b s} (hb : InBounds b s) {a : Act} (h : a.safe b = true) :
    a.overflows s = false := by
  simp only [Act.safe, Bool.and_eq_true, List.all_eq_true] at h
  have : a.upds.any (·.rhs.overflows s) = false := by
    rw [List.any_eq_false]; intro u hu; simp [u.rhs.safe_sound hb (h.2 u hu)]
  simp [Act.overflows, a.guard.safe_sound hb h.1, this]

end Tlac
