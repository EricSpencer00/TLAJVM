import Tlac.Front.Emit
import Tlac.Tool
open Tlac Tlac.Front

def usage : String := "usage: tlac SPEC.tla SPEC.cfg OUTDIR [--invariant A,B] [--strengthen A,B] [--limit N]

Writes OUTDIR/<Module>.lean (model, proofs, program) and OUTDIR/<Module>.inits.
  --invariant   prove these operators too, besides the cfg's INVARIANTs
  --strengthen  operators to add to the induction hypothesis (they are proved as well)
  --limit       states to search for a counterexample before emitting (default 20000)"

/-- Parse and evaluate constant expressions separated by lines `%%`; used by `tests/fuzz_frontend.py`. -/
def evalFile (path : String) : IO UInt32 := do
  for src in (← IO.FS.readFile path).splitOn "%%\n" do
    let r : Except String V := do
      let e ← wholeExpr (← lex src)
      let env : Env := { m := { name := "Fuzz" }, consts := [], models := [], tys := #[] }
      let ((t, _), _) ← ((infer e).run env).run []
      let some v := t.const? | throw "not constant"
      -- The same value must come out of the deep embedding that is compiled to C.
      let ⟨_, d⟩ ← t.deep
      let w := V.of (d.eval fun | .int, _ => (0 : Int) | .bool, _ => false | .str, _ => "")
      unless v == w do throw s!"INTERNAL MISMATCH {v.show} {w.show}"
      return v
    match r with
    | .ok v => IO.println v.show
    | .error e => IO.println s!"REJECT {e}"
  return 0

def main (args : List String) : IO UInt32 := do
  let rec opts (invs strs : List String) (limit : Nat) : List String → Option (List String × List String × Nat)
    | [] => some (invs, strs, limit)
    | "--invariant" :: v :: r => opts (invs ++ v.splitOn ",") strs limit r
    | "--strengthen" :: v :: r => opts invs (strs ++ v.splitOn ",") limit r
    | "--limit" :: v :: r => v.toNat?.bind fun n => opts invs strs n r
    | _ => none
  if let ["--eval", f] := args then return ← evalFile f
  let tla :: cfg :: out :: rest := args | IO.eprintln usage; return 64
  let some (invs, strs, limit) := opts [] [] 20000 rest | IO.eprintln usage; return 64
  let src ← IO.FS.readFile tla
  let csrc ← IO.FS.readFile cfg
  let res : Except String (Model × Prog) := do
    let m ← parseModule src
    let c ← (parseCfg csrc).mapError ("cfg: " ++ ·)
    let md ← elabModel m c invs strs
    return (md, ← md.prog)
  match res with
  | .error e => IO.eprintln s!"tlac: {tla}: {e}"; return 1
  | .ok (md, p) =>
    for n in md.notes do IO.eprintln s!"note: {n}"
    let ex := p.explore md.initVecs limit
    if let some (n, tr) := ex.bad then
      IO.eprintln s!"tlac: invariant {n} is violated:"
      for (a, v) in tr do IO.eprintln s!"  {a}: {p.showVec v}"
      return 2
    IO.FS.createDirAll out
    IO.FS.writeFile s!"{out}/{md.m.name}.lean" (emit md p)
    IO.FS.writeFile s!"{out}/{md.m.name}.inits" (String.join (md.initVecs.map fun v => (renderInts (p.encode v)).trimAscii.toString ++ "\n"))
    IO.eprintln s!"tlac: {md.m.name}: {p.acts.length} actions, {p.invs.length} invariants, {ex.states.size} states searched{if ex.truncated then " (truncated)" else ""}; proofs not yet checked"
    return 0
