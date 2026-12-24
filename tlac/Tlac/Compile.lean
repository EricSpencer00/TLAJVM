import Tlac.MiniC
/-! # Lowering Core to MiniC. Proved correct in `Tlac/Correct.lean`. -/
namespace Tlac
open C

def Expr.compile (tbl : List String) : {τ : Ty} → Expr τ → CE
  | _, .int z => .lit z
  | _, .bool b => .lit (b2i b)
  | _, .str x => .lit (tbl.idxOf x)
  | _, .var τ n => .load (τ, n)
  | _, .add a b => .add (a.compile tbl) (b.compile tbl)
  | _, .sub a b => .sub (a.compile tbl) (b.compile tbl)
  | _, .mul a b => .mul (a.compile tbl) (b.compile tbl)
  | _, .div a k => .div (a.compile tbl) k
  | _, .mod a k => .mod (a.compile tbl) k
  | _, .eq a b => .eq (a.compile tbl) (b.compile tbl)
  | _, .lt a b => .lt (a.compile tbl) (b.compile tbl)
  | _, .le a b => .le (a.compile tbl) (b.compile tbl)
  | _, .not a => .not (a.compile tbl)
  | _, .and a b => .and (a.compile tbl) (b.compile tbl)
  | _, .or a b => .or (a.compile tbl) (b.compile tbl)
  | _, .ite c a b => .cond (c.compile tbl) (a.compile tbl) (b.compile tbl)

def declUpds (tbl : List String) : List Upd → Nat → List Stmt
  | [], _ => []
  | u :: us, k => .decl k (u.rhs.compile tbl) :: declUpds tbl us (k + 1)

def storeUpds : List Upd → Nat → List Stmt
  | [], _ => []
  | u :: us, k => .store (u.ty, u.idx) k :: storeUpds us (k + 1)

/-- Returns `ok` iff the predicate holds, `no` iff it does not. -/
def compilePred (tbl : List String) (e : Expr .bool) : List Stmt :=
  [.decl 0 (e.compile tbl), .retIfOvf, .retIfNot 0]

/-- All right-hand sides are computed into locals before the first store, so the assignment is
simultaneous, and nothing is written unless the action is enabled and overflow-free. -/
def Act.compile (tbl : List String) (a : Act) : List Stmt :=
  compilePred tbl a.guard ++ (declUpds tbl a.upds 1 ++ (.retIfOvf :: storeUpds a.upds 1))

/-- Side conditions checked per program: variables are declared, string literals are in the table,
integer literals and divisors fit in `int64_t`. -/
def Expr.ok (vars : List Slot) (tbl : List String) : {τ : Ty} → Expr τ → Bool
  | _, .int z => decide (InRange z)
  | _, .bool _ => true
  | _, .str x => tbl.contains x
  | _, .var τ n => vars.contains (τ, n)
  | _, .div a k => a.ok vars tbl && decide (InRange ((k : Int) + 1))
  | _, .mod a k => a.ok vars tbl && decide (InRange ((k : Int) + 1))
  | _, .not a => a.ok vars tbl
  | _, .add a b | _, .sub a b | _, .mul a b | _, .lt a b | _, .le a b
  | _, .and a b | _, .or a b => a.ok vars tbl && b.ok vars tbl
  | _, .eq a b => a.ok vars tbl && b.ok vars tbl
  | _, .ite c a b => c.ok vars tbl && a.ok vars tbl && b.ok vars tbl

def Act.ok (vars : List Slot) (tbl : List String) (a : Act) : Bool :=
  a.guard.ok vars tbl && a.upds.all fun u => u.rhs.ok vars tbl && vars.contains (u.ty, u.idx)

def Prog.ok (p : Prog) : Bool :=
  decide (InRange p.strs.length) && p.init.ok p.slots p.strs && p.initAct.ok p.slots p.strs
  && p.acts.all (·.ok p.slots p.strs) && p.invs.all (·.2.ok p.slots p.strs)

/-- Exactly when does evaluating the compiled expression overflow? Stated on the TLA+ side. -/
def Expr.overflows (s : St) : {τ : Ty} → Expr τ → Bool
  | _, .add a b => a.overflows s || b.overflows s || !decide (InRange ((a.eval s : Int) + b.eval s))
  | _, .sub a b => a.overflows s || b.overflows s || !decide (InRange ((a.eval s : Int) - b.eval s))
  | _, .mul a b => a.overflows s || b.overflows s || !decide (InRange ((a.eval s : Int) * b.eval s))
  | _, .div a _ | _, .mod a _ | _, .not a => a.overflows s
  | _, .lt a b | _, .le a b => a.overflows s || b.overflows s
  | _, .eq a b => a.overflows s || b.overflows s
  | _, .and a b => a.overflows s || (a.eval s && b.overflows s)
  | _, .or a b => a.overflows s || (!(a.eval s) && b.overflows s)
  | _, .ite c a b => c.overflows s || (if c.eval s = true then a.overflows s else b.overflows s)
  | _, .int _ | _, .bool _ | _, .str _ | _, .var _ _ => false

def Act.overflows (s : St) (a : Act) : Bool :=
  a.guard.overflows s || (a.guard.eval s && a.upds.any (·.rhs.overflows s))

end Tlac
