import Tlac.Core
/-!
# MiniC: the C fragment that `tlac` prints

Every constructor corresponds to one syntactic form in `Tlac/Print.lean`. All C objects are
`int64_t`. This file is the *formal claim* about what the printed C means; that a real C compiler
agrees with it is an assumption, exercised by tests and not proved.
-/
namespace Tlac.C
open Tlac

def InRange (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
instance (z : Int) : Decidable (InRange z) := inferInstanceAs (Decidable (_ ∧ _))

inductive CE
  | lit (z : Int)
  | load (v : Slot)            -- `s->x`
  | add (a b : CE)             -- `tlac_add(a, b, &ovf)`
  | sub (a b : CE)
  | mul (a b : CE)
  | div (a : CE) (k : Nat)     -- `tlac_div(a, k+1)`
  | mod (a : CE) (k : Nat)
  | eq (a b : CE)
  | lt (a b : CE)
  | le (a b : CE)
  | not (a : CE)
  | and (a b : CE)
  | or (a b : CE)
  | cond (c a b : CE)
deriving Repr

abbrev Mem := Slot → Int

def b2i (b : Bool) : Int := if b then 1 else 0

/-- `tlac_add` & co.: the exact result, or `0` with the sticky overflow flag raised. -/
def checked (z : Int) (f : Bool) : Int × Bool := if InRange z then (z, f) else (0, true)

/-- Value, and whether evaluation raised the overflow flag. `&&`, `||` and `?:` evaluate only the
operands that C evaluates. The flag is only ever raised, so C's unspecified operand order is
irrelevant. -/
def CE.eval (m : Mem) : CE → Int × Bool
  | .lit z => (z, false)
  | .load v => (m v, false)
  | .add a b => checked ((a.eval m).1 + (b.eval m).1) ((a.eval m).2 || (b.eval m).2)
  | .sub a b => checked ((a.eval m).1 - (b.eval m).1) ((a.eval m).2 || (b.eval m).2)
  | .mul a b => checked ((a.eval m).1 * (b.eval m).1) ((a.eval m).2 || (b.eval m).2)
  | .div a k => ((a.eval m).1 / ((k : Int) + 1), (a.eval m).2)
  | .mod a k => ((a.eval m).1 % ((k : Int) + 1), (a.eval m).2)
  | .eq a b => (b2i (decide ((a.eval m).1 = (b.eval m).1)), (a.eval m).2 || (b.eval m).2)
  | .lt a b => (b2i (decide ((a.eval m).1 < (b.eval m).1)), (a.eval m).2 || (b.eval m).2)
  | .le a b => (b2i (decide ((a.eval m).1 ≤ (b.eval m).1)), (a.eval m).2 || (b.eval m).2)
  | .not a => (b2i (decide ((a.eval m).1 = 0)), (a.eval m).2)
  | .and a b =>
      if (a.eval m).1 = 0 then (0, (a.eval m).2)
      else (b2i (decide ((b.eval m).1 ≠ 0)), (a.eval m).2 || (b.eval m).2)
  | .or a b =>
      if (a.eval m).1 = 0 then (b2i (decide ((b.eval m).1 ≠ 0)), (a.eval m).2 || (b.eval m).2)
      else (1, (a.eval m).2)
  | .cond c a b =>
      if (c.eval m).1 = 0 then ((b.eval m).1, (c.eval m).2 || (b.eval m).2)
      else ((a.eval m).1, (c.eval m).2 || (a.eval m).2)

inductive Status | ok | no | overflow
deriving DecidableEq, Repr, Inhabited

inductive Stmt
  | decl (n : Nat) (e : CE)    -- `const int64_t tn = e;`
  | retIfOvf                   -- `if (ovf) return TLAC_OVERFLOW;`
  | retIfNot (n : Nat)         -- `if (!tn) return TLAC_NO;`
  | store (v : Slot) (n : Nat) -- `s->x = tn;`
deriving Repr

def Mem.set (m : Mem) (v : Slot) (z : Int) : Mem := fun w => if v = w then z else m w
def setLocal (l : Nat → Int) (n : Nat) (z : Int) : Nat → Int := fun k => if n = k then z else l k

/-- A function body, followed by an implicit `return TLAC_OK;`. -/
def exec : List Stmt → Mem → (Nat → Int) → Bool → Status × Mem
  | [], m, _, _ => (.ok, m)
  | .decl n e :: r, m, l, f => exec r m (setLocal l n (e.eval m).1) (f || (e.eval m).2)
  | .retIfOvf :: r, m, l, f => if f then (.overflow, m) else exec r m l f
  | .retIfNot n :: r, m, l, f => if l n = 0 then (.no, m) else exec r m l f
  | .store v n :: r, m, l, f => exec r (m.set v (l n)) l f

/-- Run a function body from its entry: `ovf = 0`, locals not yet declared. -/
def run (body : List Stmt) (m : Mem) : Status × Mem := exec body m (fun _ => 0) false

end Tlac.C
