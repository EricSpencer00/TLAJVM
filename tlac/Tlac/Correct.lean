import Tlac.Compile
import Tlac.Machine
/-! # The lowering is correct

`exec_act` characterises every outcome of running a compiled action. Nothing here is specific to a
particular specification.
-/
namespace Tlac
open C

/-- Machine representation of a value. -/
def enc (tbl : List String) : (τ : Ty) → τ.denote → Int
  | .int, z => z
  | .bool, b => b2i b
  | .str, x => tbl.idxOf x

/-- Values that have a machine representation. -/
def Valid (tbl : List String) : (τ : Ty) → τ.denote → Prop
  | .int, z => InRange z
  | .bool, _ => True
  | .str, x => x ∈ tbl

/-- The C memory `m` represents the TLA+ state `s` on the declared variables. -/
def Rep (vars : List Slot) (tbl : List String) (s : St) (m : Mem) : Prop :=
  ∀ v ∈ vars, m v = enc tbl v.1 (s v.1 v.2) ∧ Valid tbl v.1 (s v.1 v.2)

instance (vars s t) : Decidable (Agree vars s t) :=
  inferInstanceAs (Decidable (∀ v ∈ vars, s v.1 v.2 = t v.1 v.2))

theorem Rep.congr {vars tbl s t m} (h : Rep vars tbl s m) (a : Agree vars t s) :
    Rep vars tbl t m := by
  intro v hv; rw [a v hv]; exact h v hv

theorem b2i_eq_zero {b : Bool} : b2i b = 0 ↔ b = false := by cases b <;> simp [b2i]

theorem b2i_inj {a b : Bool} : b2i a = b2i b ↔ a = b := by cases a <;> cases b <;> simp [b2i]

theorem idxOf_inj {tbl : List String} {a b : String} (ha : a ∈ tbl) (hb : b ∈ tbl) :
    tbl.idxOf a = tbl.idxOf b ↔ a = b := by
  constructor
  · intro h
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 ha)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hb)
    rw [← h1, ← h2]; simp [h]
  · intro h; rw [h]

/-- The machine encoding is injective, so C's `==` decides TLA+ equality. -/
theorem enc_inj {tbl : List String} {τ : Ty} {a b : τ.denote} (ha : Valid tbl τ a)
    (hb : Valid tbl τ b) : enc tbl τ a = enc tbl τ b ↔ a = b := by
  cases τ with
  | int => exact Iff.rfl
  | bool => exact b2i_inj
  | str => exact Int.ofNat_inj.trans (idxOf_inj ha hb)

theorem inRange_ediv {z : Int} {k : Nat} (h : InRange z) : InRange (z / ((k : Int) + 1)) := by
  unfold InRange at *
  have hk : (0 : Int) < (k : Int) + 1 := by omega
  constructor
  · apply (Int.le_ediv_iff_mul_le hk).2
    have : (-9223372036854775808 : Int) * ((k : Int) + 1) ≤ -9223372036854775808 := by omega
    omega
  · apply Int.le_of_lt_add_one
    apply (Int.ediv_lt_iff_lt_mul hk).2
    have : (9223372036854775807 + 1 : Int) ≤ (9223372036854775807 + 1) * ((k : Int) + 1) := by omega
    omega

theorem inRange_emod {z : Int} {k : Nat} (hk : InRange ((k : Int) + 1)) :
    InRange (z % ((k : Int) + 1)) := by
  unfold InRange at *
  have h1 := Int.emod_nonneg z (b := (k : Int) + 1) (by omega)
  have h2 := Int.emod_lt_of_pos z (b := (k : Int) + 1) (by omega)
  omega

theorem checked_snd {z f} : (checked z f).2 = (f || !decide (InRange z)) := by
  unfold checked; split <;> simp_all

theorem checked_fst {z f} (h : InRange z) : (checked z f).1 = z := by simp [checked, h]

/-- What it means for a compiled expression to be right in a given state. -/
def Sim (tbl : List String) (s : St) (m : Mem) {τ : Ty} (e : Expr τ) : Prop :=
  ((e.compile tbl).eval m).2 = e.overflows s ∧
  (e.overflows s = false →
    ((e.compile tbl).eval m).1 = enc tbl τ (e.eval s) ∧ Valid tbl τ (e.eval s))

/-- **Expression correctness.** The overflow flag is raised exactly when `overflows` says so, and
otherwise the C value represents the mathematical value. -/
theorem Expr.compile_correct {vars tbl s m} (hr : Rep vars tbl s m) {τ : Ty} (e : Expr τ)
    (hok : e.ok vars tbl = true) : Sim tbl s m e := by
  induction e with
  | int z => simpa [Sim, compile, CE.eval, overflows, Expr.eval, enc, Valid, ok] using hok
  | bool b => simp [Sim, compile, CE.eval, overflows, Expr.eval, enc, Valid]
  | str x => simpa [Sim, compile, CE.eval, overflows, Expr.eval, enc, Valid, ok] using hok
  | var τ n =>
    have := hr (τ, n) (by simpa [ok] using hok)
    simpa [Sim, compile, CE.eval, overflows, Expr.eval] using this
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    obtain ⟨b1, b2⟩ := ihb hok.2
    refine ⟨?_, fun h => ?_⟩
    · simp only [compile, CE.eval, checked_snd, overflows, a1, b1]
      cases ha : a.overflows s <;> cases hb : b.overflows s <;> simp
      rw [(a2 ha).1, (b2 hb).1]; rfl
    · simp only [overflows, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h
      obtain ⟨⟨ha, hb⟩, hz⟩ := h
      simp only [compile, CE.eval, (a2 ha).1, (b2 hb).1]
      exact ⟨checked_fst hz, hz⟩
  | div a k iha =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    refine ⟨by simpa [compile, CE.eval, overflows] using a1, fun h => ?_⟩
    have ha := a2 (by simpa [overflows] using h)
    simp only [compile, CE.eval, ha.1]
    exact ⟨rfl, inRange_ediv ha.2⟩
  | mod a k iha =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    refine ⟨by simpa [compile, CE.eval, overflows] using a1, fun h => ?_⟩
    have ha := a2 (by simpa [overflows] using h)
    simp only [compile, CE.eval, ha.1]
    exact ⟨rfl, inRange_emod hok.2⟩
  | eq a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    obtain ⟨b1, b2⟩ := ihb hok.2
    refine ⟨by simp [compile, CE.eval, overflows, a1, b1], fun h => ?_⟩
    simp only [overflows, Bool.or_eq_false_iff] at h
    have ha := a2 h.1
    have hb := b2 h.2
    refine ⟨?_, trivial⟩
    simp only [compile, CE.eval, ha.1, hb.1, enc, Expr.eval]
    congr 1
    exact decide_eq_decide.2 (enc_inj ha.2 hb.2)
  | lt a b iha ihb | le a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    obtain ⟨b1, b2⟩ := ihb hok.2
    refine ⟨by simp [compile, CE.eval, overflows, a1, b1], fun h => ?_⟩
    simp only [overflows, Bool.or_eq_false_iff] at h
    refine ⟨?_, trivial⟩
    simp only [compile, CE.eval, (a2 h.1).1, (b2 h.2).1]
    rfl
  | not a iha =>
    obtain ⟨a1, a2⟩ := iha hok
    refine ⟨by simp [compile, CE.eval, overflows, a1], fun h => ⟨?_, trivial⟩⟩
    have ha := (a2 (by simpa [overflows] using h)).1
    simp only [compile, CE.eval, ha, enc, Expr.eval]
    cases a.eval s <;> simp [b2i]
  | and a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    obtain ⟨b1, b2⟩ := ihb hok.2
    cases ha : a.overflows s with
    | true =>
      refine ⟨?_, fun h => by simp [overflows, ha] at h⟩
      simp only [compile, CE.eval, overflows, ha]
      split <;> simp [a1, ha]
    | false =>
      have ea := (a2 ha).1
      cases va : a.eval s with
      | false =>
        simp [Sim, compile, CE.eval, overflows, ha, a1, ea, enc, b2i, va, Expr.eval, Valid]
      | true =>
        refine ⟨by simp [compile, CE.eval, overflows, ha, a1, ea, enc, b2i, va, b1], fun h => ?_⟩
        have hb : b.overflows s = false := by simpa [overflows, ha, va] using h
        have eb := (b2 hb).1
        refine ⟨?_, trivial⟩
        simp only [compile, CE.eval, ea, eb, enc, Expr.eval, va]
        cases b.eval s <;> simp [b2i]
  | or a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨a1, a2⟩ := iha hok.1
    obtain ⟨b1, b2⟩ := ihb hok.2
    cases ha : a.overflows s with
    | true =>
      refine ⟨?_, fun h => by simp [overflows, ha] at h⟩
      simp only [compile, CE.eval, overflows, ha]
      split <;> simp [a1, ha]
    | false =>
      have ea := (a2 ha).1
      cases va : a.eval s with
      | true =>
        simp [Sim, compile, CE.eval, overflows, ha, a1, ea, enc, b2i, va, Expr.eval, Valid]
      | false =>
        refine ⟨by simp [compile, CE.eval, overflows, ha, a1, ea, enc, b2i, va, b1], fun h => ?_⟩
        have hb : b.overflows s = false := by simpa [overflows, ha, va] using h
        have eb := (b2 hb).1
        refine ⟨?_, trivial⟩
        simp only [compile, CE.eval, ea, eb, enc, Expr.eval, va]
        cases b.eval s <;> simp [b2i]
  | ite c a b ihc iha ihb =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨c1, c2⟩ := ihc hok.1.1
    obtain ⟨a1, a2⟩ := iha hok.1.2
    obtain ⟨b1, b2⟩ := ihb hok.2
    cases hc : c.overflows s with
    | true =>
      refine ⟨?_, fun h => by simp [overflows, hc] at h⟩
      simp only [compile, CE.eval, overflows, hc]
      split <;> simp [c1, hc]
    | false =>
      have ec := (c2 hc).1
      cases vc : c.eval s with
      | true =>
        have e0 : enc tbl .bool true ≠ 0 := by simp [enc, b2i]
        rw [vc] at ec
        simp only [Sim, compile, CE.eval, overflows, hc, c1, ec, e0, vc, Expr.eval, a1]
        simpa using a2
      | false =>
        have e0 : enc tbl .bool false = 0 := by simp [enc, b2i]
        rw [vc] at ec
        simp only [Sim, compile, CE.eval, overflows, hc, c1, ec, e0, vc, Expr.eval, b1]
        simpa using b2

/-! ## Statements -/

theorem exec_pred {vars tbl s m} (hr : Rep vars tbl s m) (e : Expr .bool)
    (hok : e.ok vars tbl = true) (rest : List Stmt) (l : Nat → Int) :
    ∃ l', exec (compilePred tbl e ++ rest) m l false =
      if e.overflows s then (.overflow, m)
      else if e.eval s then exec rest m l' false else (.no, m) := by
  obtain ⟨h1, h2⟩ := e.compile_correct hr hok
  refine ⟨setLocal l 0 ((e.compile tbl).eval m).1, ?_⟩
  simp only [compilePred, List.cons_append, List.nil_append, exec, h1, Bool.false_or]
  cases ho : e.overflows s with
  | true => simp
  | false =>
    have h3 := (h2 ho).1
    simp only [setLocal, h3, enc]
    cases e.eval s <;> simp [b2i]

/-- Declarations compute every right-hand side in the *old* memory. -/
theorem exec_decls {vars tbl s m} (hr : Rep vars tbl s m) (rest : List Stmt) :
    ∀ (us : List Upd) (k : Nat) (l : Nat → Int) (f : Bool),
      (us.all fun u => u.rhs.ok vars tbl) = true →
      ∃ l', exec (declUpds tbl us k ++ rest) m l f =
          exec rest m l' (f || us.any (·.rhs.overflows s)) ∧
        (∀ j, j < k → l' j = l j) ∧
        (us.any (·.rhs.overflows s) = false → ∀ i (h : i < us.length),
          l' (k + i) = enc tbl us[i].ty (us[i].rhs.eval s) ∧ Valid tbl us[i].ty (us[i].rhs.eval s))
  | [], k, l, f, _ => ⟨l, by simp [declUpds], fun _ _ => rfl, fun _ i h => by simp at h⟩
  | u :: us, k, l, f, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨h1, h2⟩ := u.rhs.compile_correct hr hok.1
    obtain ⟨l', e1, e2, e3⟩ := exec_decls hr rest us (k + 1)
      (setLocal l k ((u.rhs.compile tbl).eval m).1) (f || u.rhs.overflows s) (by simpa using hok.2)
    refine ⟨l', ?_, ?_, ?_⟩
    · simp only [declUpds, List.cons_append, exec, h1, e1, List.any_cons, Bool.or_assoc]
    · intro j hj
      rw [e2 j (by omega)]; simp [setLocal]; omega
    · intro hf i hi
      simp only [List.any_cons, Bool.or_eq_false_iff] at hf
      cases i with
      | zero =>
        have := h2 hf.1
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [e2 k (by omega)]; simpa [setLocal] using this
      | succ i =>
        have := e3 hf.2 i (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem Rep.set {vars tbl s m} (h : Rep vars tbl s m) {τ n} {v : τ.denote} {z : Int}
    (hz : z = enc tbl τ v) (hv : Valid tbl τ v) :
    Rep ((τ, n) :: vars) tbl (s.set τ n v) (m.set (τ, n) z) := by
  rintro ⟨τ', n'⟩ hw
  by_cases he : (τ, n) = (τ', n')
  · cases he; simpa [St.set, Mem.set, hz] using hv
  · have := h (τ', n') ((List.mem_cons.1 hw).resolve_left fun h => he h.symm)
    by_cases ht : τ = τ'
    · subst ht
      have hn : n ≠ n' := fun h => he (by rw [h])
      simpa [St.set, Mem.set, hn] using this
    · simpa [St.set, Mem.set, ht] using this

/-- Stores establish the representation on every slot that was represented before or is written. -/
theorem exec_stores {tbl} {s : St} :
    ∀ (us : List Upd) (vars : List Slot) (k : Nat) (l : Nat → Int) (acc : St) (m : Mem),
      Rep vars tbl acc m →
      (∀ i (h : i < us.length), l (k + i) = enc tbl us[i].ty (us[i].rhs.eval s) ∧
        Valid tbl us[i].ty (us[i].rhs.eval s)) →
      ∃ m', exec (storeUpds us k) m l false = (.ok, m') ∧
        ∀ W : List Slot, (∀ v ∈ W, v ∈ vars ∨ v ∈ us.map fun u => (u.ty, u.idx)) →
          Rep W tbl (applyUpds s us acc) m'
  | [], _, _, _, _, m, h, _ => ⟨m, rfl, fun _ hW v hv => h v (by simpa using hW v hv)⟩
  | u :: us, vars, k, l, acc, m, h, hl => by
    have h0 := hl 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    simp only [storeUpds, exec, applyUpds]
    obtain ⟨m', e, hm⟩ := exec_stores us _ (k + 1) l _ _ (h.set (n := u.idx) h0.1 h0.2) (by
      intro i hi
      have := hl (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    refine ⟨m', e, fun W hW => hm W fun v hv => ?_⟩
    have := hW v hv
    simp only [List.map_cons, List.mem_cons] at this ⊢
    rcases this with h | h | h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
    · exact .inr h

/-- **Action correctness**, all outcomes: overflow exactly when predicted, disabled exactly when the
guard is false (memory untouched in both cases), and otherwise the represented state is exactly the
TLA+ successor. -/
theorem exec_act {vars tbl s m} (hr : Rep vars tbl s m) (a : Act) (hok : a.ok vars tbl = true) :
    (a.overflows s = true → run (a.compile tbl) m = (.overflow, m)) ∧
    (a.overflows s = false → a.guard.eval s = false → run (a.compile tbl) m = (.no, m)) ∧
    (a.overflows s = false → a.guard.eval s = true →
      ∃ m', run (a.compile tbl) m = (.ok, m') ∧ Rep vars tbl (a.next s) m') := by
  simp only [Act.ok, Bool.and_eq_true] at hok
  obtain ⟨l1, h1⟩ := exec_pred hr a.guard hok.1
    (declUpds tbl a.upds 1 ++ (.retIfOvf :: storeUpds a.upds 1)) (fun _ => 0)
  obtain ⟨l2, h2, -, h3⟩ := exec_decls hr (.retIfOvf :: storeUpds a.upds 1) a.upds 1 l1 false
    (List.all_eq_true.2 fun u hu => (Bool.and_eq_true _ _ ▸ List.all_eq_true.1 hok.2 u hu).1)
  have hrun : run (a.compile tbl) m = _ := h1
  rw [h2] at hrun
  simp only [Act.overflows]
  cases hg : a.guard.overflows s with
  | true => simp [hrun, hg]
  | false =>
    cases he : a.guard.eval s with
    | false => simp [hrun, hg, he]
    | true =>
      cases hu : a.upds.any (·.rhs.overflows s) with
      | true => simp [hrun, hg, he, hu, exec]
      | false =>
        obtain ⟨m', h4, h5⟩ := exec_stores (s := s) a.upds vars 1 l2 s m hr (h3 hu)
        simp only [hg, he, hu, exec, Bool.or_false] at hrun
        simp only [Bool.false_eq_true, ite_false, ite_true] at hrun
        refine ⟨by simp, by simp, fun _ _ => ⟨m', hrun.trans h4, h5 vars fun _ h => .inl h⟩⟩

/-- **Predicate correctness**: a compiled predicate answers `ok`/`no` truthfully or reports overflow,
and never writes. -/
theorem run_pred {vars tbl s m} (hr : Rep vars tbl s m) (e : Expr .bool)
    (hok : e.ok vars tbl = true) :
    run (compilePred tbl e) m =
      (if e.overflows s then .overflow else if e.eval s then .ok else .no, m) := by
  obtain ⟨l, h⟩ := exec_pred hr e hok [] (fun _ => 0)
  rw [List.append_nil] at h
  rw [run, h]
  split
  · rfl
  · split <;> rfl

/-- Specification of a compiled predicate `e` that stands for the proposition `P`. -/
structure CheckSpec (tbl : List String) (e : Expr .bool) (s : St) (m : Mem) (P : Prop) : Prop where
  ok : run (compilePred tbl e) m = (.ok, m) → P
  no : run (compilePred tbl e) m = (.no, m) → ¬ P
  answers : e.overflows s = false →
    run (compilePred tbl e) m = (.ok, m) ∨ run (compilePred tbl e) m = (.no, m)
  pure : (run (compilePred tbl e) m).2 = m

theorem check_correct {vars tbl s m P} (hr : Rep vars tbl s m) {e : Expr .bool}
    (hok : e.ok vars tbl = true) (h : P ↔ e.eval s = true) : CheckSpec tbl e s m P := by
  have hp := run_pred hr e hok
  constructor <;> rw [hp] <;> cases e.overflows s <;> cases he : e.eval s <;> simp_all

/-! ## Whole programs -/

def Expr.isTrue : {τ : Ty} → Expr τ → Bool
  | _, .bool b => b
  | _, _ => false

/-- The initialiser mentions no variable and writes every one of them. -/
def Prog.initOk (p : Prog) : Bool :=
  p.initAct.guard.isTrue && p.initAct.upds.all (·.rhs.ok [] p.strs)
  && p.initAct.upds.all (fun u => !u.rhs.overflows fun | .int, _ => (0 : Int) | .bool, _ => false | .str, _ => "")
  && p.slots.all fun v => (p.initAct.upds.map fun u => (u.ty, u.idx)).contains v

/-- The initialiser works from *arbitrary* memory: C callers pass uninitialised storage. -/
theorem init_correct {p : Prog} {s : St} (h : p.initOk = true)
    (hs : Agree p.slots s (p.initAct.next fun | .int, _ => (0 : Int) | .bool, _ => false | .str, _ => ""))
    (m : Mem) : ∃ m', run (p.initAct.compile p.strs) m = (.ok, m') ∧ Rep p.slots p.strs s m' := by
  simp only [Prog.initOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg, ho⟩, hv⟩, hc⟩ := h
  generalize (fun | .int, _ => (0 : Int) | .bool, _ => false | .str, _ => "" : St) = z at hs hv
  have h0 : Rep [] p.strs z m := by intro v hv; simp at hv
  have hg' : p.initAct.guard = .bool true := by
    revert hg; cases p.initAct.guard <;> simp [Expr.isTrue]
  obtain ⟨l1, h1⟩ := exec_pred h0 (.bool true) rfl
    (declUpds p.strs p.initAct.upds 1 ++ (.retIfOvf :: storeUpds p.initAct.upds 1)) (fun _ => 0)
  obtain ⟨l2, h2, -, h3⟩ := exec_decls h0 (.retIfOvf :: storeUpds p.initAct.upds 1) p.initAct.upds 1 l1 false ho
  have hu : p.initAct.upds.any (·.rhs.overflows z) = false := by
    rw [List.any_eq_false]; intro u hu
    simpa using List.all_eq_true.1 hv u hu
  obtain ⟨m', h4, h5⟩ := exec_stores (s := z) p.initAct.upds [] 1 l2 z m h0 (h3 hu)
  refine ⟨m', ?_, (h5 p.slots fun v hv => .inr ?_).congr hs⟩
  · rw [Act.compile, hg', run, h1, h2, hu]
    simpa [Expr.overflows, Expr.eval, exec] using h4
  · simpa using List.all_eq_true.1 hc v hv

/-- Run a sequence of action calls. Calls that report `no` or `overflow` leave memory unchanged and
the caller may carry on, so all sequences are covered. -/
def runCalls (p : Prog) : List (Fin p.acts.length) → Mem → Mem
  | [], m => m
  | i :: is, m => runCalls p is (run (p.acts[i].compile p.strs) m).2

/-- A model `(S, Init, Next)` in ordinary Lean, linked to a deep-embedded program. -/
structure Linked (p : Prog) {S : Type} (toSt : S → St) (Next : S → S → Prop) : Prop where
  ok : p.ok = true
  /-- Every enabled deep action is a `Next` step of the readable model. -/
  sound : ∀ s, ∀ a ∈ p.acts, a.guard.eval (toSt s) = true →
    ∃ t, Next s t ∧ Agree p.slots (toSt t) (a.next (toSt s))
  /-- Every `Next` step is taken by some deep action. -/
  complete : ∀ s t, Next s t → ∃ a ∈ p.acts, a.rel p.slots (toSt s) (toSt t)

theorem Linked.of_iff {p : Prog} {S : Type} {toSt : S → St} {Next : S → S → Prop}
    (ok : p.ok = true) (ofSt : St → S) (h : ∀ x, Agree p.slots (toSt (ofSt x)) x)
    (hn : ∀ s t, Next s t ↔ ∃ a ∈ p.acts, a.rel p.slots (toSt s) (toSt t)) : Linked p toSt Next where
  ok := ok
  sound s a ha hg := ⟨ofSt (a.next (toSt s)), (hn _ _).2 ⟨a, ha, hg, h _⟩, h _⟩
  complete s t := (hn s t).1

/-- **C refinement.** From a memory representing a reachable state, after *any* sequence of calls the
memory still represents a reachable state. -/
theorem Linked.runCalls_reachable {p : Prog} {S : Type} {toSt : S → St} {Init : S → Prop}
    {Next : S → S → Prop} (L : Linked p toSt Next) :
    ∀ (is : List (Fin p.acts.length)) (s : S) (m : Mem), Reachable Init Next s →
      Rep p.slots p.strs (toSt s) m →
      ∃ t, Reachable Init Next t ∧ Rep p.slots p.strs (toSt t) (runCalls p is m)
  | [], s, _, hs, hr => ⟨s, hs, hr⟩
  | i :: is, s, m, hs, hr => by
    have hmem : p.acts[i] ∈ p.acts := List.getElem_mem _
    have hok : p.acts[i].ok p.slots p.strs = true := by
      have := L.ok
      simp only [Prog.ok, Bool.and_eq_true] at this
      exact List.all_eq_true.1 this.1.2 _ hmem
    obtain ⟨h1, h2, h3⟩ := exec_act hr p.acts[i] hok
    simp only [runCalls]
    cases ho : p.acts[i].overflows (toSt s) with
    | true => rw [h1 ho]; exact L.runCalls_reachable is s m hs hr
    | false =>
      cases hg : p.acts[i].guard.eval (toSt s) with
      | false => rw [h2 ho hg]; exact L.runCalls_reachable is s m hs hr
      | true =>
        obtain ⟨m', e, hr'⟩ := h3 ho hg
        obtain ⟨t, hn, ha⟩ := L.sound s _ hmem hg
        rw [e]
        exact L.runCalls_reachable is t m' (.step hs hn) (hr'.congr ha)

/-- **No spurious refusals.** If the model can take a step, some C action either performs exactly
that step or reports overflow. -/
theorem Linked.step_available {p : Prog} {S : Type} {toSt : S → St} {Next : S → S → Prop}
    (L : Linked p toSt Next) {s t : S} {m : Mem} (hr : Rep p.slots p.strs (toSt s) m)
    (hn : Next s t) : ∃ a ∈ p.acts, a.rel p.slots (toSt s) (toSt t) ∧
      (run (a.compile p.strs) m = (.overflow, m) ∨
       ∃ m', run (a.compile p.strs) m = (.ok, m') ∧ Rep p.slots p.strs (toSt t) m') := by
  obtain ⟨a, ha, hrel⟩ := L.complete s t hn
  have hok : a.ok p.slots p.strs = true := by
    have := L.ok
    simp only [Prog.ok, Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.1.2 _ ha
  obtain ⟨h1, -, h3⟩ := exec_act hr a hok
  refine ⟨a, ha, hrel, ?_⟩
  cases ho : a.overflows (toSt s) with
  | true => exact .inl (h1 ho)
  | false =>
    obtain ⟨m', e, hr'⟩ := h3 ho hrel.1
    exact .inr ⟨m', e, hr'.congr hrel.2⟩

end Tlac
