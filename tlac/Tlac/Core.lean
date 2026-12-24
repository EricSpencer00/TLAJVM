/-!
# Core: a typed, deep-embedded subset of TLA+

States assign a value to every *slot* (a type and an index). An action is a guarded simultaneous
assignment; nondeterminism lives in the *list* of actions of a program.
-/
namespace Tlac

inductive Ty | int | bool | str
deriving DecidableEq, Repr, Inhabited

/-- TLA+ integers are unbounded, so `int` denotes `Int`, not a machine integer. -/
@[reducible, simp] def Ty.denote : Ty → Type
  | .int => Int
  | .bool => Bool
  | .str => String

instance : (τ : Ty) → DecidableEq τ.denote
  | .int => inferInstanceAs (DecidableEq Int)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .str => inferInstanceAs (DecidableEq String)

abbrev Slot := Ty × Nat
abbrev St := (τ : Ty) → Nat → τ.denote

inductive Expr : Ty → Type
  | int (z : Int) : Expr .int
  | bool (b : Bool) : Expr .bool
  | str (s : String) : Expr .str
  | var (τ : Ty) (n : Nat) : Expr τ
  | add (a b : Expr .int) : Expr .int
  | sub (a b : Expr .int) : Expr .int
  | mul (a b : Expr .int) : Expr .int
  /-- `a \div (k+1)`: the divisor is a positive literal by construction. -/
  | div (a : Expr .int) (k : Nat) : Expr .int
  /-- `a % (k+1)` -/
  | mod (a : Expr .int) (k : Nat) : Expr .int
  | eq {τ : Ty} (a b : Expr τ) : Expr .bool
  | lt (a b : Expr .int) : Expr .bool
  | le (a b : Expr .int) : Expr .bool
  | not (a : Expr .bool) : Expr .bool
  | and (a b : Expr .bool) : Expr .bool
  | or (a b : Expr .bool) : Expr .bool
  | ite {τ : Ty} (c : Expr .bool) (a b : Expr τ) : Expr τ

/-- Mathematical meaning. For a positive divisor, `Int.ediv`/`Int.emod` round towards minus
infinity, which is how TLA+ defines `\div` and `%`. -/
def Expr.eval (s : St) : {τ : Ty} → Expr τ → τ.denote
  | _, .int z => z
  | _, .bool b => b
  | _, .str x => x
  | _, .var τ n => s τ n
  | _, .add a b => (a.eval s : Int) + b.eval s
  | _, .sub a b => (a.eval s : Int) - b.eval s
  | _, .mul a b => (a.eval s : Int) * b.eval s
  | _, .div a k => (a.eval s : Int) / ((k : Int) + 1)
  | _, .mod a k => (a.eval s : Int) % ((k : Int) + 1)
  | _, .eq a b => decide (a.eval s = b.eval s)
  | _, .lt a b => decide ((a.eval s : Int) < b.eval s)
  | _, .le a b => decide ((a.eval s : Int) ≤ b.eval s)
  | _, .not a => !(a.eval s)
  | _, .and a b => (a.eval s) && (b.eval s)
  | _, .or a b => (a.eval s) || (b.eval s)
  | _, .ite c a b => if c.eval s = true then a.eval s else b.eval s

def St.set (s : St) (τ : Ty) (n : Nat) (v : τ.denote) : St := fun τ' n' =>
  if h : τ = τ' then if n = n' then h ▸ v else s τ' n' else s τ' n'

/-- One conjunct `x' = rhs`. -/
structure Upd where
  ty : Ty
  idx : Nat
  rhs : Expr ty

structure Act where
  name : String
  guard : Expr .bool
  upds : List Upd

/-- Write the already-evaluated right-hand sides (all evaluated in `s`) into `acc`. -/
def applyUpds (s : St) : List Upd → St → St
  | [], acc => acc
  | u :: us, acc => applyUpds s us (acc.set u.ty u.idx (u.rhs.eval s))

def Act.next (a : Act) (s : St) : St := applyUpds s a.upds s

/-- States agree on the declared variables. -/
def Agree (vars : List Slot) (s t : St) : Prop := ∀ v ∈ vars, s v.1 v.2 = t v.1 v.2

/-- The transition relation of one action. -/
def Act.rel (vars : List Slot) (a : Act) (s t : St) : Prop :=
  a.guard.eval s = true ∧ Agree vars t (a.next s)

structure Prog where
  name : String
  /-- Slots with their TLA+ variable names. -/
  vars : List (Slot × String)
  /-- Every string literal that can occur; a string is its index in C. -/
  strs : List String
  init : Expr .bool
  /-- A guarded assignment that establishes one particular initial state. -/
  initAct : Act
  acts : List Act
  invs : List (String × Expr .bool)
  /-- cfg `CONSTRAINT`: only bounds test exploration. No theorem depends on it. -/
  constr : Expr .bool

abbrev Prog.slots (p : Prog) : List Slot := p.vars.map (·.1)

end Tlac
