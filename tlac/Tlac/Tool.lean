import Tlac.Explore
import Tlac.Print
/-!
# Per-program tool: write the C files and check C output against the Core semantics

The expected results come from `Expr.eval`, `Act.next` and `overflows`, never from the MiniC
semantics, so a test failure can expose an error in MiniC, the printer, the runtime or the C compiler.
-/
namespace Tlac
open C

def status (ovf holds : Bool) : Nat := if ovf then 2 else if holds then 0 else 1

def renderInts (xs : List Int) : String := String.join (xs.map fun z => s!" {z}")

/-- Expected status and successor of action `a`. -/
def Prog.expectAct (p : Prog) (a : Act) (v : Vec) : Nat × Vec :=
  let s := p.toSt v
  let st := status (a.overflows s) (a.guard.eval s)
  (st, if st == 0 then p.ofSt (a.next s) else v)

def Prog.expectVec (p : Prog) (v : Vec) : String :=
  let s := p.toSt v
  let pred (e : Expr .bool) := status (e.overflows s) (e.eval s)
  s!"S{renderInts (p.encode v)}\nI {pred p.init}{String.join (p.invs.map fun (_, e) => s!" {pred e}")}\n" ++
  String.join (p.acts.map fun a =>
    let (r, w) := p.expectAct a v
    s!"{a.name} {r}{renderInts (p.encode w)}\n")

/-- Well-typed states around the int64 limits, reachable or not. -/
def Prog.edgeStates (p : Prog) (base : List Vec) : List Vec :=
  let m : Int := 9223372036854775807
  let edge : List Int := [-m - 1, -m, -3, -2, -1, 0, 1, 2, 3, m - 3, m - 2, m - 1, m]
  let subst (v : Vec) (i : Nat) : List Vec := match v[i]? with
    | some (.int _) => edge.map fun z => v.set! i (.int z)
    | some (.bool _) => [true, false].map fun b => v.set! i (.bool b)
    | some (.str _) => p.strs.map fun s => v.set! i (.str s)
    | none => []
  let one := base.flatMap fun v => (List.range v.size).flatMap (subst v)
  let two := (one.take 400).flatMap fun v => (List.range v.size).flatMap (subst v)
  (one ++ two).eraseDups

def readInts (ws : List String) : Option (List Int) := ws.mapM String.toInt?

def words (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

def Prog.canonicalInit (p : Prog) : Vec := p.ofSt (p.initAct.next (p.toSt #[]))

/-- Check a C trace line by line. Returns the number of steps taken per action. -/
def Prog.replay (p : Prog) (lines : List String) : Except String (List (String × Nat)) := do
  let parse (l : String) : Except String (String × Nat × Vec) := match words l with
    | a :: r :: xs => match r.toNat?, (readInts xs).bind p.decode with
      | some r, some v => .ok (a, r, v)
      | _, _ => .error s!"unreadable line: {l}"
    | _ => .error s!"unreadable line: {l}"
  let first :: rest := lines | throw "empty trace"
  let ("Init", 0, v0) ← parse first | throw "trace must start with Init"
  unless p.init.eval (p.toSt v0) do throw "C initial state violates Init"
  let mut v := v0
  let mut counts := p.acts.map fun a => (a.name, 0)
  for (l, k) in rest.zipIdx do
    let (name, r, w) ← parse l
    let some a := p.acts.find? (·.name == name) | throw s!"step {k + 1}: unknown action {name}"
    let (r', w') := p.expectAct a v
    unless r == r' && w == w' do
      throw s!"step {k + 1}: {name} from [{p.showVec v}]: C gave status {r} [{p.showVec w}], Lean gives {r'} [{p.showVec w'}]"
    if let some (n, _) := p.invs.find? fun (_, e) => !(e.eval (p.toSt w)) then
      throw s!"step {k + 1}: invariant {n} violated in [{p.showVec w}]"
    if r == 0 then counts := counts.map fun (n, c) => if n == name then (n, c + 1) else (n, c)
    v := w
  return counts

partial def stdinLines : IO (List String) := do
  let h ← IO.getStdin
  let s ← h.readToEnd
  return (s.splitOn "\n").filter (· ≠ "")

def toolMain (p : Prog) (args : List String) : IO UInt32 := do
  match args with
  | ["c", dir] =>
    let n := cid p.name
    unless namesDistinct p do throw (.userError "names collide in C")
    IO.FS.createDirAll dir
    IO.FS.writeFile s!"{dir}/{n}.h" (header p)
    IO.FS.writeFile s!"{dir}/{n}.c" (source p)
    IO.FS.writeFile s!"{dir}/{n}_meta.h" (testMeta p)
    return 0
  | ["vectors", inits, limit] =>
    -- Initial states are read as machine vectors, produced by `tlac inits`.
    let vs := ((← IO.FS.lines inits).toList.filterMap fun l => (readInts (words l)).bind p.decode)
    let ex := p.explore vs (limit.toNat?.getD 10000)
    if let some (n, _) := ex.bad then throw (.userError s!"invariant {n} is violated")
    let edges := p.edgeStates (ex.states.toList.take 12)
    for v in ex.states.toList ++ edges do IO.println (renderInts (p.encode v)).trimAscii.toString
    IO.eprintln s!"{ex.states.size} reachable states{if ex.truncated then " (truncated)" else " (complete within the constraint)"}, {edges.length} edge states"
    return 0
  | ["graph", inits, limit] =>
    -- The explored graph, for comparison with TLC.
    let vs := ((← IO.FS.lines inits).toList.filterMap fun l => (readInts (words l)).bind p.decode)
    let ex := p.explore vs (limit.toNat?.getD 10000)
    for v in ex.states do
      IO.println s!"N|{p.showVec v}"
      for (i, w) in p.succs v do
        if p.constr.eval (p.toSt w) then
          IO.println s!"E|{p.showVec v}|{(p.acts[i]?.map (·.name)).getD "?"}|{p.showVec w}"
    return 0
  | ["expect"] =>
    for l in ← stdinLines do
      match (readInts (words l)).bind p.decode with
      | some v => IO.print (p.expectVec v)
      | none => throw (.userError s!"bad state: {l}")
    return 0
  | ["replay"] =>
    match p.replay (← stdinLines) with
    | .ok cs =>
      let never := cs.filter (·.2 == 0)
      IO.println s!"replayed; steps taken: {", ".intercalate (cs.map fun (n, c) => s!"{n}={c}")}"
      unless never.isEmpty do
        IO.println s!"never taken in this trace: {", ".intercalate (never.map (·.1))}"
      return 0
    | .error e => IO.eprintln s!"MISMATCH: {e}"; return 1
  | _ => IO.eprintln "usage: c DIR | vectors INITS LIMIT | expect < states | replay < trace"; return 64

end Tlac
