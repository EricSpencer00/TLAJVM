import Tlac.Correct
import Std.Data.HashMap
/-! # Bounded execution of the Core semantics, used for testing only -/
namespace Tlac

inductive V | int (z : Int) | bool (b : Bool) | str (s : String)
deriving BEq, Hashable, Repr, Inhabited

def V.ty : V → Ty | .int _ => .int | .bool _ => .bool | .str _ => .str

def V.show : V → String
  | .int z => toString z
  | .bool b => if b then "TRUE" else "FALSE"
  | .str s => "\"" ++ s ++ "\""

abbrev Vec := Array V

def V.of : {τ : Ty} → τ.denote → V
  | .int, z => .int z
  | .bool, b => .bool b
  | .str, s => .str s

namespace Prog

def toSt (p : Prog) (v : Vec) : St := fun τ n =>
  match p.slots.idxOf? (τ, n) with
  | some i => match τ, v[i]? with
    | .int, some (.int z) => z
    | .bool, some (.bool b) => b
    | .str, some (.str s) => s
    | .int, _ => (0 : Int) | .bool, _ => false | .str, _ => ""
  | none => match τ with | .int => (0 : Int) | .bool => false | .str => ""

def ofSt (p : Prog) (s : St) : Vec := (p.slots.map fun (τ, n) => V.of (s τ n)).toArray

def showVec (p : Prog) (v : Vec) : String :=
  " ".intercalate ((p.vars.zip v.toList).map fun ((_, n), x) => s!"{n}={x.show}")

/-- Machine representation, the way C stores it. -/
def encode (p : Prog) (v : Vec) : List Int := v.toList.map fun
  | .int z => z | .bool b => C.b2i b | .str s => p.strs.idxOf s

def decode (p : Prog) (xs : List Int) : Option Vec := do
  guard (xs.length == p.vars.length)
  let vs ← (p.vars.zip xs).mapM fun ((((τ, _), _)), z) => match τ with
    | .int => some (.int z)
    | .bool => if z == 0 then some (.bool false) else if z == 1 then some (.bool true) else none
    | .str => if z < 0 then none else p.strs[z.toNat]?.map .str
  return vs.toArray

/-- Successors by deep semantics: `(action index, state)`. -/
def succs (p : Prog) (v : Vec) : List (Nat × Vec) :=
  let s := p.toSt v
  p.acts.zipIdx.filterMap fun (a, i) => if a.guard.eval s then some (i, p.ofSt (a.next s)) else none

structure Explored where
  /-- States in breadth-first order. -/
  states : Array Vec
  truncated : Bool
  /-- First violation: invariant name and trace. -/
  bad : Option (String × List (String × Vec))

/-- Breadth-first search within `constr`, at most `limit` states. -/
partial def explore (p : Prog) (inits : List Vec) (limit : Nat) : Explored := Id.run do
  let mut seen : Std.HashMap Vec (Option (String × Vec)) := {}
  let mut order : Array Vec := #[]
  let mut truncated := false
  let mut head := 0
  let violated (v : Vec) : Option String :=
    (p.invs.find? fun (_, e) => !(e.eval (p.toSt v))).map (·.1)
  let rec trace (seen : Std.HashMap Vec (Option (String × Vec))) (v : Vec) (acc : List (String × Vec)) (fuel : Nat) :=
    match fuel with
    | 0 => acc
    | f + 1 => match seen[v]? with
      | some (some (a, u)) => trace seen u ((a, v) :: acc) f
      | _ => ("Init", v) :: acc
  let mut queue : Array (Option (String × Vec) × Vec) := (inits.map (none, ·)).toArray
  while head < queue.size do
    let (from_, v) := queue[head]!
    head := head + 1
    if seen.contains v then continue
    if let some n := violated v then
      return { states := order, truncated, bad := some (n, trace (seen.insert v from_) v [] (order.size + 2)) }
    unless p.constr.eval (p.toSt v) do continue
    if order.size ≥ limit then
      truncated := true
      break
    seen := seen.insert v from_
    order := order.push v
    for (i, w) in p.succs v do
      unless seen.contains w do queue := queue.push (some ((p.acts[i]?.map (·.name)).getD "?", v), w)
  return { states := order, truncated, bad := none }

end Prog
end Tlac
