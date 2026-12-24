import Tlac.Front.Analyze
import Tlac.Print
import Tlac.Bounds
/-! # Emitting the Lean module for a specification (untrusted: Lean re-checks all of it) -/
namespace Tlac.Front

def leanKw : List String :=
  ["at", "end", "from", "if", "then", "else", "do", "let", "in", "fun", "have", "show", "by", "open",
   "section", "where", "with", "match", "def", "theorem", "instance", "class", "structure", "Type",
   "Prop", "Sort", "variable", "universe", "import", "namespace", "private", "protected", "local",
   "macro", "syntax", "notation", "infix", "prefix", "postfix", "return", "for", "while", "mut",
   "try", "catch", "finally", "abbrev", "example", "axiom", "inductive", "mutual", "export",
   "attribute", "deriving", "extends", "opaque", "unsafe", "partial", "nonrec", "calc", "suffices",
   "forall", "exists", "elab", "set_option", "unless", "break", "continue", "true", "false", "_"]

def q (n : String) : String := if leanKw.contains n || !(n.toList.headD '0').isAlpha then s!"«{n}»" else n

/-- Names used by the generated infrastructure; a TLA+ operator with such a name gets a suffix. -/
def infra : List String :=
  ["State", "Typing", "Inductive", "prog", "toSt", "ofSt", "initial", "linked", "main", "St", "Expr",
   "Act", "Prog", "Ty", "V", "C", "Int", "Nat", "List", "String", "Bool", "Reachable", "Behavior",
   "Agree", "Rep", "Slot", "Upd", "Bounds", "bounds"]
def u (n : String) : String := if infra.contains n then n ++ "_tla" else q n

def tyLean : Ty → String | .int => "Int" | .bool => "Bool" | .str => "String"
def strLit (s : String) : String := "\"" ++ s ++ "\""
def intLean (z : Int) : String := if z < 0 then s!"({z})" else toString z
def _root_.Tlac.V.lean : V → String
  | .int z => intLean z
  | .bool b => toString b
  | .str s => strLit s

def T.ty : T → Ty
  | .lit v | .cst _ v => v.ty
  | .var _ τ _ | .bv _ τ => τ
  | .bin o _ _ => if [BOp.add, .sub, .mul, .div, .mod].contains o then .int else .bool
  | .ite _ a _ => a.ty
  | _ => .bool

mutual
/-- As a Lean value. -/
partial def T.val (vars : List String) (t : T) : String :=
  let g := T.val vars
  match t with
  | .lit v => v.lean
  | .cst n _ => u n
  | .var i _ p => (if p then "s'." else "s.") ++ q (vars.getD i "?")
  | .bv n _ => q n
  | .bin .add a b => s!"({g a} + {g b})"
  | .bin .sub a b => s!"({g a} - {g b})"
  | .bin .mul a b => s!"({g a} * {g b})"
  | .bin .div a b => s!"({g a} / {g b})"
  | .bin .mod a b => s!"({g a} % {g b})"
  | .ite c a b => s!"(if {T.prop vars c} then {g a} else {g b})"
  | t => s!"(decide {T.prop vars t})"

/-- As a Lean proposition. -/
partial def T.prop (vars : List String) (t : T) : String :=
  let g := T.prop vars
  let v := T.val vars
  let rel (a : T) (o : String) (b : T) : String :=
    -- keep integer literals from defaulting to `Nat`
    match a with
    | .lit (.int z) => s!"(({intLean z} : Int) {o} {v b})"
    | _ => s!"({v a} {o} {v b})"
  match t with
  | .lit (.bool b) => if b then "True" else "False"
  | .cst .. | .var .. | .bv .. | .lit _ => s!"({v t} = true)"
  | .bin .eq a b => rel a "=" b
  | .bin .ne a b => rel a "≠" b
  | .bin .lt a b => rel a "<" b
  | .bin .le a b => rel a "≤" b
  | .bin .gt a b => rel a ">" b
  | .bin .ge a b => rel a "≥" b
  | .bin .and a b => s!"({g a} ∧ {g b})"
  | .bin .or a b => s!"({g a} ∨ {g b})"
  | .bin .imp a b => s!"({g a} → {g b})"
  | .bin .iff a b => s!"({g a} ↔ {g b})"
  | .bin .. => "False /- ill-typed -/"
  | .not a => s!"(¬ {g a})"
  | .ite c a b => s!"(if {g c} then {g a} else {g b})"
  | .conj [] => "True"
  | .conj ts => "(" ++ " ∧ ".intercalate (ts.map g) ++ ")"
  | .disj [] => "False"
  | .disj ts => "(" ++ " ∨ ".intercalate (ts.map g) ++ ")"
  | .range x l h => s!"({rel l "≤" x} ∧ {rel x "≤" h})"
  | .oneOf x xs => s!"({v x} ∈ ([{", ".intercalate (xs.map v)}] : List {tyLean x.ty}))"
  | .quant ex n τ d b =>
    let dom := s!"([{", ".intercalate (d.map V.lean)}] : List {tyLean τ})"
    s!"({if ex then "∃" else "∀"} {q n} ∈ {dom}, {g b})"
end

/-- Definition bodies, one conjunct or disjunct per line. -/
partial def T.lines (vars : List String) : T → List String
  | .conj ts@(_ :: _ :: _) => (ts.map (T.prop vars)).mapIdx fun i l => (if i == 0 then "  " else "  ∧ ") ++ l
  | .disj ts@(_ :: _ :: _) => (ts.map (T.prop vars)).mapIdx fun i l => (if i == 0 then "  " else "  ∨ ") ++ l
  | t => ["  " ++ T.prop vars t]

/-! ## Deep embedding -/

abbrev AnyE := (τ : Ty) × Expr τ

def coerce (τ : Ty) (e : AnyE) : Except String (Expr τ) :=
  if h : e.1 = τ then .ok (h ▸ e.2) else .error "internal: ill-typed tree"

def andAll : List (Expr .bool) → Expr .bool
  | [] => .bool true | [e] => e | e :: es => .and e (andAll es)
def orAny : List (Expr .bool) → Expr .bool
  | [] => .bool false | [e] => e | e :: es => .or e (orAny es)

partial def T.deep (t : T) : Except String AnyE := do
  let g := T.deep
  let i (t : T) : Except String (Expr .int) := do coerce .int (← g t)
  let b (t : T) : Except String (Expr .bool) := do coerce .bool (← g t)
  let same (x y : T) : Except String (Expr .bool) := do
    let ⟨τ, x⟩ ← g x
    return .eq x (← coerce τ (← g y))
  let bool (e : Expr .bool) : Except String AnyE := return ⟨.bool, e⟩
  let int (e : Expr .int) : Except String AnyE := return ⟨.int, e⟩
  match t with
  | .lit (.int z) | .cst _ (.int z) => int (.int z)
  | .lit (.bool z) | .cst _ (.bool z) => bool (.bool z)
  | .lit (.str z) | .cst _ (.str z) => return ⟨.str, .str z⟩
  | .var k τ false => return ⟨τ, .var τ k⟩
  | .var _ _ true => throw "internal: primed variable left over"
  | .bv n _ => throw s!"internal: unbound {n}"
  | .bin .add x y => int (.add (← i x) (← i y))
  | .bin .sub x y => int (.sub (← i x) (← i y))
  | .bin .mul x y => int (.mul (← i x) (← i y))
  | .bin .div x (.lit (.int k)) => int (.div (← i x) (k.toNat - 1))
  | .bin .mod x (.lit (.int k)) => int (.mod (← i x) (k.toNat - 1))
  | .bin .div .. | .bin .mod .. => throw "internal: divisor"
  | .bin .eq x y | .bin .iff x y => bool (← same x y)
  | .bin .ne x y => bool (.not (← same x y))
  | .bin .lt x y => bool (.lt (← i x) (← i y))
  | .bin .le x y => bool (.le (← i x) (← i y))
  | .bin .gt x y => bool (.lt (← i y) (← i x))
  | .bin .ge x y => bool (.le (← i y) (← i x))
  | .bin .and x y => bool (.and (← b x) (← b y))
  | .bin .or x y => bool (.or (← b x) (← b y))
  | .bin .imp x y => bool (.or (.not (← b x)) (← b y))
  | .not x => bool (.not (← b x))
  | .ite c x y =>
    let ⟨τ, x⟩ ← g x
    return ⟨τ, .ite (← b c) x (← coerce τ (← g y))⟩
  | .conj ts => bool (andAll (← ts.mapM b))
  | .disj ts => bool (orAny (← ts.mapM b))
  | .range x l h => bool (.and (.le (← i l) (← i x)) (.le (← i x) (← i h)))
  | .oneOf x xs => bool (orAny (← xs.mapM (same x)))
  | .quant ex n _ d body =>
    let es ← d.mapM fun v => b (body.subst n v)
    bool (if ex then orAny es else andAll es)

def deepBool (t : T) : Except String (Expr .bool) := do coerce .bool (← t.deep)

def tyDot : Ty → String | .int => ".int" | .bool => ".bool" | .str => ".str"

def exprSrc : {τ : Ty} → Expr τ → String
  | _, .int z => s!"(.int {intLean z})"
  | _, .bool b => s!"(.bool {b})"
  | _, .str s => s!"(.str {strLit s})"
  | _, .var τ n => s!"(.var {tyDot τ} {n})"
  | _, .add a b => s!"(.add {exprSrc a} {exprSrc b})"
  | _, .sub a b => s!"(.sub {exprSrc a} {exprSrc b})"
  | _, .mul a b => s!"(.mul {exprSrc a} {exprSrc b})"
  | _, .div a k => s!"(.div {exprSrc a} {k})"
  | _, .mod a k => s!"(.mod {exprSrc a} {k})"
  | _, .eq (τ := τ) a b => s!"(.eq (τ := {tyDot τ}) {exprSrc a} {exprSrc b})"
  | _, .lt a b => s!"(.lt {exprSrc a} {exprSrc b})"
  | _, .le a b => s!"(.le {exprSrc a} {exprSrc b})"
  | _, .not a => s!"(.not {exprSrc a})"
  | _, .and a b => s!"(.and {exprSrc a} {exprSrc b})"
  | _, .or a b => s!"(.or {exprSrc a} {exprSrc b})"
  | _, .ite c a b => s!"(.ite {exprSrc c} {exprSrc a} {exprSrc b})"

def actName (l : String) : String := "act_" ++ C.cid l

def chkName (x : String) : String := "chk_" ++ C.cid x

def actSrc (a : Act) : String :=
  s!"def {actName a.name} : Act where\n  name := {strLit a.name}\n  guard := {exprSrc a.guard}\n  upds := [\n" ++
  ",\n".intercalate (a.upds.map fun u => s!"    ⟨{tyDot u.ty}, {u.idx}, {exprSrc u.rhs}⟩") ++ "]\n"

partial def T.strings : T → List String
  | .lit (.str s) | .cst _ (.str s) => [s]
  | .lit _ | .cst .. | .var .. | .bv .. => []
  | .bin _ a b => a.strings ++ b.strings
  | .not a => a.strings
  | .ite c a b => c.strings ++ a.strings ++ b.strings
  | .conj ts | .disj ts => ts.flatMap T.strings
  | .range x l h => x.strings ++ l.strings ++ h.strings
  | .oneOf x xs => x.strings ++ xs.flatMap T.strings
  | .quant _ _ _ d b => d.filterMap (fun | .str s => some s | _ => none) ++ b.strings

def Br.toAct (tys : Array Ty) (b : Br) : Except String Act := do
  let upds ← b.asgn.mapM fun (i, t) => do
    let τ := tys[i]!
    return { ty := τ, idx := i, rhs := ← coerce τ (← t.deep) : Upd }
  return { name := b.label, guard := ← deepBool (.conj b.guards), upds }

def Model.prog (md : Model) : Except String Prog := do
  let init :: _ := md.inits | throw "no initial state"
  let strs := (md.init.strings ++ md.leaves.flatMap (·.t.strings) ++ md.invs.flatMap (·.2.strings)).eraseDups
  let p : Prog := {
    name := md.m.name
    vars := md.m.vars.zipIdx.map fun (n, i) => ((md.tys[i]!, i), n)
    strs := if strs.isEmpty then [""] else strs
    init := ← deepBool md.init
    initAct := { (← init.toAct md.tys) with name := "Init", guard := .bool true }
    acts := ← md.leaves.flatMap (·.branches) |>.mapM (·.toAct md.tys)
    invs := ← md.invs.mapM fun (n, t) => do return (n, ← deepBool t)
    constr := ← deepBool md.constr }
  unless p.ok do throw "an integer constant does not fit int64_t"
  unless C.namesDistinct p do throw "names collide or are not valid in C"
  return p

def Model.initVecs (md : Model) : List Vec :=
  md.inits.map fun b => ((List.range md.tys.size).map fun i => ((b.asgn.lookup i).bind T.const?).getD (.int 0)).toArray

/-! ## The module -/

def emit (md : Model) (p : Prog) : String := Id.run do
  let vars := md.m.vars
  let ns := q md.m.name
  let n := vars.length
  let mut o := ""
  let ini := u md.initName
  let nxt := u md.nextName
  let ints := intervals md
  let strs := stringSets md
  let invs := md.invs.filter fun (x, _) => x != md.initName
  o := o ++ s!"import Tlac\n/-!\n# {md.m.name}: generated by `tlac` from `{md.m.name}.tla`. Do not edit.\n\n"
  o := o ++ "Part 1 transcribes the specification and is what a reader should compare with the TLA+ source:\n"
  o := o ++ "the translation from TLA+ text to these definitions is **not** proved. Everything after it is\n"
  o := o ++ "checked by Lean's kernel. A disjunct `\\E x \\in S : A \\/ B` of the next-state relation is split in two,\nand quantifiers range over the cfg's constants.\n"
  for x in md.notes do o := o ++ s!"\n* Note: {x}."
  o := o ++ s!"\n-/\nset_option linter.all false\nset_option maxHeartbeats 1000000\nopen Tlac\nnamespace {ns}\n\n/-! ## 1. The specification -/\n\n"
  o := o ++ "@[ext] structure State where\n" ++ String.join (vars.mapIdx fun i x => s!"  {q x} : {tyLean md.tys[i]!}\n") ++ "deriving DecidableEq, Repr\n\n"
  for (c, v) in md.consts do
    match v with
    | .v v => o := o ++ s!"/-- CONSTANT, value from the cfg. -/\nabbrev {u c} : {tyLean v.ty} := {v.lean}\n"
    | .set _ => pure ()
  o := o ++ s!"\ndef {ini} (s : State) : Prop :=\n" ++ "\n".intercalate (md.init.lines vars) ++ "\n\n"
  for l in md.leaves do
    o := o ++ s!"def {u l.name} (s s' : State) : Prop :=\n" ++ "\n".intercalate (l.t.lines vars) ++ "\n\n"
  o := o ++ s!"def {nxt} (s s' : State) : Prop :=\n  " ++ " ∨ ".intercalate (md.leaves.map fun l => s!"{u l.name} s s'") ++ "\n\n"
  for (x, t) in invs do
    o := o ++ s!"def {u x} (s : State) : Prop :=\n" ++ "\n".intercalate (t.lines vars) ++ "\n\n"
  -- typing
  let typing : List String := (List.range n).flatMap fun i =>
    let f := "s." ++ q (vars.getD i "")
    match md.tys[i]! with
    | .bool => []
    | .str => [s!"{f} ∈ ([{", ".intercalate (strs[i]!.map strLit)}] : List String)"]
    | .int => (match ints[i]!.lo with | some z => [s!"{intLean z} ≤ {f}"] | _ => []) ++
              (match ints[i]!.hi with | some z => [s!"{f} ≤ {intLean z}"] | _ => [])
  o := o ++ "/-! ## 2. Type safety and invariants -/\n\n/-- Inferred typing invariant. Integer and Boolean variables are typed by `State` already; this adds\nthe strings a variable can hold and the integer bounds that were found. -/\n"
  o := o ++ "def Typing (s : State) : Prop :=\n  " ++ (if typing.isEmpty then "True" else "\n  ∧ ".intercalate typing) ++ "\n\n"
  o := o ++ "def Inductive (s : State) : Prop :=\n  Typing s" ++ String.join (invs.map fun (x, _) => s!" ∧ {u x} s") ++ "\n\n"
  let unfoldI := ", ".intercalate (["Inductive", "Typing"] ++ invs.map fun (x, _) => u x)
  o := o ++ s!"theorem init_inductive (s : State) (h : {ini} s) : Inductive s := by\n  tlac_inductive [{ini}, {unfoldI}]\n\n"
  for l in md.leaves do
    o := o ++ s!"theorem {q (l.name ++ "_inductive")} (s s' : State) (hi : Inductive s) (h : {u l.name} s s') : Inductive s' := by\n  tlac_inductive [{u l.name}, {unfoldI}]\n\n"
  o := o ++ s!"theorem next_inductive (s s' : State) (hi : Inductive s) (h : {nxt} s s') : Inductive s' := by\n  unfold {nxt} at h\n"
  if md.leaves.length > 1 then
    o := o ++ s!"  rcases h with {" | ".intercalate (md.leaves.map fun _ => "h")}\n"
  for l in md.leaves do o := o ++ s!"  · exact {q (l.name ++ "_inductive")} s s' hi h\n"
  o := o ++ s!"\ntheorem reachable_inductive \{s : State} (h : Reachable {ini} {nxt} s) : Inductive s :=\n  h.invariant init_inductive next_inductive\n\n"
  o := o ++ s!"/-- **Type safety** of every reachable state. -/\ntheorem type_safety \{s : State} (h : Reachable {ini} {nxt} s) : Typing s := (reachable_inductive h).1\n\n"
  for ((x, _), k) in invs.zipIdx do
    let proj := String.join (List.replicate (k + 1) ".2") ++ (if k + 1 == invs.length then "" else ".1")
    o := o ++ s!"/-- **Invariant** `{x}` holds in every reachable state. -/\ntheorem {q (x ++ "_invariant")} \{s : State} (h : Reachable {ini} {nxt} s) : {u x} s := (reachable_inductive h){proj}\n\n"
    o := o ++ s!"/-- `Init /\\ [][Next]_vars => []{x}`, over infinite behaviours with stuttering. -/\ntheorem {q (x ++ "_always")} \{σ : Nat → State} (h : Behavior {ini} {nxt} σ) (n : Nat) : {u x} (σ n) := {q (x ++ "_invariant")} (h.reachable n)\n\n"
  -- deep
  o := o ++ "/-! ## 3. The program that is compiled to C, and its equivalence with part 1 -/\n\n"
  let cases (a : String) (f : Nat → String) (sfx : String) : String :=
    String.join ((List.range n).map fun i => s!"  | {tyDot md.tys[i]!}, {i} => {a}{f i}{sfx}\n")
  o := o ++ "def toSt (s : State) : (τ : Ty) → Nat → τ.denote\n" ++ cases "s." (fun i => q (vars.getD i "")) "" ++
    "  | .int, _ => (0 : Int)\n  | .bool, _ => false\n  | .str, _ => \"\"\n\n"
  o := o ++ "def ofSt (x : St) : State where\n" ++ String.join ((List.range n).map fun i => s!"  {q (vars.getD i "")} := x {tyDot md.tys[i]!} {i}\n") ++ "\n"
  for a in p.acts do o := o ++ actSrc a ++ "\n"
  for (x, e) in p.invs do o := o ++ s!"def {chkName x} : Expr .bool :=\n  {exprSrc e}\n\n"
  o := o ++ "def prog : Prog where\n" ++ s!"  name := {strLit p.name}\n  vars := [" ++
    ", ".intercalate (p.vars.map fun ((τ, i), x) => s!"(({tyDot τ}, {i}), {strLit x})") ++ "]\n" ++
    s!"  strs := [{", ".intercalate (p.strs.map strLit)}]\n  init := {exprSrc p.init}\n" ++
    s!"  initAct := \{ name := \"Init\", guard := .bool true, upds := [" ++
    ", ".intercalate (p.initAct.upds.map fun u => s!"⟨{tyDot u.ty}, {u.idx}, {exprSrc u.rhs}⟩") ++ "] }\n" ++
    s!"  acts := [{", ".intercalate (p.acts.map (actName ·.name))}]\n" ++
    s!"  invs := [{", ".intercalate (p.invs.map fun (x, _) => s!"({strLit x}, {chkName x})")}]\n" ++
    s!"  constr := {exprSrc p.constr}\n\n"
  for l in md.leaves do
    let rels := " ∨ ".intercalate (l.branches.map fun b => s!"{actName b.label}.rel prog.slots (toSt s) (toSt s')")
    let defs := ", ".intercalate (u l.name :: l.branches.map (actName ·.label))
    let rels := if l.branches.isEmpty then "False" else rels
    o := o ++ s!"theorem {q (l.name ++ "_link")} (s s' : State) : {u l.name} s s' ↔ ({rels}) := by\n  tlac_link [{defs}, prog, toSt]\n\n"
  o := o ++ s!"theorem next_link (s s' : State) : {nxt} s s' ↔ ∃ a ∈ prog.acts, a.rel prog.slots (toSt s) (toSt s') := by\n"
  o := o ++ s!"  unfold {nxt}\n  rw [{", ".intercalate (md.leaves.map fun l => q (l.name ++ "_link"))}]\n  simp only [prog, List.mem_cons, List.not_mem_nil, or_false, false_or, exists_eq_or_imp, exists_eq_left, or_assoc]\n\n"
  o := o ++ "theorem ofSt_agree (x : St) : Agree prog.slots (toSt (ofSt x)) x := by\n  simp [Agree, prog, Prog.slots, toSt, ofSt]\n\n"
  o := o ++ s!"/-- The compiled program and the specification have the same transitions. -/\ntheorem linked : Linked prog toSt {nxt} :=\n  .of_iff (by decide) ofSt ofSt_agree next_link\n\n"
  o := o ++ s!"theorem init_link (s : State) : {ini} s ↔ prog.init.eval (toSt s) = true := by\n  tlac_pred [{ini}, prog, toSt]\n\n"
  -- C
  o := o ++ "/-! ## 4. The C program, at the level of MiniC semantics -/\n\n"
  let s0 := (md.initVecs.headD #[]).toList.zipIdx.map fun (v, i) => s!"{q (vars.getD i "")} := {v.lean}"
  o := o ++ s!"def initial : State := \{ {", ".intercalate s0} }\n\ntheorem initial_init : {ini} initial := by\n  rw [init_link]; decide\n\n"
  o := o ++ s!"/-- `{C.cid p.name}_init` establishes the initial state whatever the memory held before. -/\ntheorem c_init (m : C.Mem) : ∃ m', C.run (prog.initAct.compile prog.strs) m = (.ok, m') ∧ Rep prog.slots prog.strs (toSt initial) m' :=\n  init_correct (by decide) (by decide) m\n\n"
  o := o ++ s!"/-- **C safety.** After `init` and any sequence of action calls, the C state represents a reachable\nstate of the specification, so it is well typed and satisfies every invariant. -/\ntheorem c_safety (m : C.Mem) (calls : List (Fin prog.acts.length)) :\n    ∃ s, Rep prog.slots prog.strs (toSt s) (runCalls prog calls (C.run (prog.initAct.compile prog.strs) m).2) ∧\n      Reachable {ini} {nxt} s ∧ Typing s" ++ String.join (invs.map fun (x, _) => s!" ∧ {u x} s") ++ " := by\n"
  o := o ++ s!"  obtain ⟨m', e, hr⟩ := c_init m\n  rw [e]\n  obtain ⟨s, hs, hr'⟩ := linked.runCalls_reachable calls initial m' (.init initial_init) hr\n  exact ⟨s, hr', hs, reachable_inductive hs⟩\n\n"
  for (x, _) in invs do
    o := o ++ s!"theorem {q (x ++ "_link")} (s : State) : {u x} s ↔ {chkName x}.eval (toSt s) = true := by\n  tlac_pred [{u x}, {chkName x}, toSt]\n\n"
    o := o ++ s!"/-- `{C.cid p.name}_check_{C.cid x}` tells the truth, writes nothing, and answers unless arithmetic overflows. -/\ntheorem {q ("c_check_" ++ x)} \{s : State} \{m : C.Mem} (hr : Rep prog.slots prog.strs (toSt s) m) :\n    CheckSpec prog.strs {chkName x} (toSt s) m ({u x} s) :=\n  check_correct hr (by decide) ({q (x ++ "_link")} s)\n\n"
  let bounded := (List.range n).all fun i => md.tys[i]! != .int || (ints[i]!.lo.isSome && ints[i]!.hi.isSome)
  let box : Bounds := (List.range n).filterMap fun i =>
    if md.tys[i]! == .int then do return (i, ← ints[i]!.lo, ← ints[i]!.hi) else none
  if bounded && p.acts.all (·.safe box) then
    o := o ++ s!"def bounds : Bounds := [{", ".intercalate (box.map fun (i, l, h) => s!"({i}, {intLean l}, {intLean h})")}]\n\n"
    o := o ++ "/-- **No overflow.** In reachable states no action can report `TLAC_OVERFLOW`. -/\n"
    o := o ++ s!"theorem c_no_overflow \{s : State} (h : Reachable {ini} {nxt} s) : ∀ a ∈ prog.acts, a.overflows (toSt s) = false := by\n  have ht := type_safety h\n  have hb : InBounds bounds (toSt s) := by\n    simp [InBounds, bounds, toSt, Typing] at ht ⊢ <;> omega\n  intro a ha\n  exact Act.safe_sound hb (List.all_eq_true.1 (by decide : prog.acts.all (·.safe bounds) = true) a ha)\n\n"
  else
    o := o ++ "/- No `c_no_overflow` theorem: the inferred bounds do not exclude overflow, so a long enough run\nof the C program may report `TLAC_OVERFLOW` (leaving its state unchanged). -/\n\n"
  o := o ++ s!"end {ns}\n\n#eval Tlac.audit `{ns}\n"
  return o

end Tlac.Front
