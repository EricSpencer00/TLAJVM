import Tlac.Front.Parse
/-! # Elaboration: names, constants, types, and actions as guarded assignments (untrusted) -/
namespace Tlac.Front

inductive Bind | val (t : T) (τ : Ty) | expr (e : E)

structure Env where
  m : Module
  consts : List (String × CVal)
  models : List String
  /-- `none` while a variable's type is still being inferred. -/
  tys : Array (Option Ty)
  loc : List (String × Bind) := []
  stack : List String := []

/-- State: bound names already used, so that every binder in the output is unique. -/
abbrev M := ReaderT Env (StateT (List String) (Except String))

def tyName : Ty → String | .int => "Int" | .bool => "BOOLEAN" | .str => "STRING"

def expect (what : String) (want got : Ty) : M Unit :=
  unless want == got do throw s!"type error: {what} should be {tyName want} but is {tyName got}"

partial def T.map (f : T → Option T) (t : T) : T :=
  match f t with
  | some r => r
  | none =>
    let g := T.map f
    match t with
    | .lit _ | .cst .. | .var .. | .bv .. => t
    | .bin o a b => .bin o (g a) (g b)
    | .not a => .not (g a)
    | .ite c a b => .ite (g c) (g a) (g b)
    | .conj ts => .conj (ts.map g)
    | .disj ts => .disj (ts.map g)
    | .range x l h => .range (g x) (g l) (g h)
    | .oneOf x xs => .oneOf (g x) (xs.map g)
    | .quant e n τ d b => .quant e n τ d (g b)

partial def T.any (p : T → Bool) (t : T) : Bool :=
  let g := T.any p
  p t || match t with
  | .lit _ | .cst .. | .var .. | .bv .. => false
  | .bin _ a b => g a || g b
  | .not a => g a
  | .ite c a b => g c || g a || g b
  | .conj ts | .disj ts => ts.any g
  | .range x l h => g x || g l || g h
  | .oneOf x xs => g x || xs.any g
  | .quant _ _ _ _ b => g b

def T.primed (t : T) : Bool := t.any fun | .var _ _ true => true | _ => false
def T.prime (t : T) : T := t.map fun | .var i τ _ => some (.var i τ true) | _ => none
def T.subst (n : String) (v : V) (t : T) : T :=
  t.map fun | .bv k _ => if k == n then some (.lit v) else none | _ => none

/-- Evaluate a closed tree. -/
partial def T.const? (t : T) : Option V :=
  let c := T.const?
  let int2 (a b : T) (f : Int → Int → V) : Option V := do
    match ← c a, ← c b with | .int x, .int y => some (f x y) | _, _ => none
  let bool (a : T) : Option Bool := do match ← c a with | .bool x => some x | _ => none
  match t with
  | .lit v | .cst _ v => some v
  | .var .. | .bv .. => none
  | .bin .add a b => int2 a b (.int <| · + ·)
  | .bin .sub a b => int2 a b (.int <| · - ·)
  | .bin .mul a b => int2 a b (.int <| · * ·)
  | .bin .div a b => int2 a b (.int <| · / ·)
  | .bin .mod a b => int2 a b (.int <| · % ·)
  | .bin .lt a b => int2 a b (.bool <| · < ·)
  | .bin .le a b => int2 a b (.bool <| · ≤ ·)
  | .bin .gt a b => int2 a b (.bool <| · > ·)
  | .bin .ge a b => int2 a b (.bool <| · ≥ ·)
  | .bin .eq a b => do return .bool ((← c a) == (← c b))
  | .bin .ne a b => do return .bool ((← c a) != (← c b))
  | .bin .and a b => do return .bool ((← bool a) && (← bool b))
  | .bin .or a b => do return .bool ((← bool a) || (← bool b))
  | .bin .imp a b => do return .bool (!(← bool a) || (← bool b))
  | .bin .iff a b => do return .bool ((← bool a) == (← bool b))
  | .not a => do return .bool (!(← bool a))
  | .ite i a b => do if ← bool i then c a else c b
  | .conj ts => do return .bool ((← ts.mapM bool).all id)
  | .disj ts => do return .bool ((← ts.mapM bool).any id)
  | .range x l h => do
    match ← c x, ← c l, ← c h with | .int x, .int l, .int h => some (.bool (l ≤ x && x ≤ h)) | _, _, _ => none
  | .oneOf x xs => do return .bool ((← xs.mapM c).contains (← c x))
  | .quant ex n _ d b => do
    let rs ← d.mapM fun v => bool (b.subst n v)
    return .bool (if ex then rs.any id else rs.all id)

def rangeLimit : Nat := 100000

def reserved : List String := ["s", "s'", "State", "Init", "Next"]

def fresh (n : String) : M String := do
  let used ← get
  let env ← read
  let bad (x : String) := used.contains x || reserved.contains x || env.m.vars.contains x ||
    env.m.consts.contains x || env.m.defs.any (·.name == x)
  let rec go (k : Nat) : Nat → String
    | 0 => s!"{n}_{k}"
    | f + 1 => if bad s!"{n}_{k}" then go (k + 1) f else s!"{n}_{k}"
  let r := if bad n then go 2 1000 else n
  modify (r :: ·)
  return r

/-- TLA+ forbids rebinding a name that is already in scope. -/
def notInScope (n : String) : M Unit := do
  let env ← read
  if (env.loc.lookup n).isSome || env.m.vars.contains n || env.m.consts.contains n ||
      env.m.defs.any (·.name == n) then throw s!"{n} is already in scope"

def under {α} (n : String) (d : Def) (args : List (String × Bind)) (k : E → M α) : M α := do
  if (← read).stack.contains n then throw s!"{n} is recursive"
  for (x, _) in args do
    if (← read).m.vars.contains x || (← read).m.consts.contains x || (← read).m.defs.any (·.name == x) then
      throw s!"parameter {x} of {n} is already in scope"
  let b ← match d.body with
    | .ok b => pure b
    | .error e => throw s!"{n}: {e}"
  let saved := (← read)
  let r ← withReader (fun env => { env with loc := args, stack := n :: env.stack }) do
    try k b catch e =>
      let msg : String := e
      throw (if saved.stack.isEmpty then s!"{n}: {msg}" else msg)
  return r

mutual
/-- Elaborate an expression to a value of basic type. -/
partial def infer (e : E) : M (T × Ty) := do
  let env ← read
  match e with
  | .num z => return (.lit (.int z), .int)
  | .bool b => return (.lit (.bool b), .bool)
  | .str s =>
    -- A model value differs from every string, but is represented by the string of its name.
    if env.models.contains s then throw s!"string \"{s}\" collides with the model value {s}"
    return (.lit (.str s), .str)
  | .id n args =>
    if let some b := env.loc.lookup n then
      match b with
      | .val t τ => return (t, τ)
      | .expr _ => throw s!"{n} is a set, not a value"
    if let some i := env.m.vars.idxOf? n then
      match env.tys[i]? with
      | some (some τ) => return (.var i τ false, τ)
      | _ => throw s!"the type of variable {n} is not determined by Init"
    if env.m.consts.contains n then
      match env.consts.lookup n with
      | some (.v v) => return (.cst n v, v.ty)
      | some (.set _) => throw s!"constant {n} is a set, not a value"
      | none => throw s!"constant {n} has no value in the cfg"
    let some d := env.m.defs.find? (·.name == n) | throw s!"unknown operator {n}"
    unless d.params.length == args.length do throw s!"{n} expects {d.params.length} arguments"
    let as ← args.mapM infer
    under n d (d.params.zip (as.map fun (t, τ) => .val t τ)) infer
  | .prime e =>
    let (t, τ) ← infer e
    if t.primed then throw "double prime"
    return (t.prime, τ)
  | .un "~" e => return (.not (← asTy "operand of ~" .bool e), .bool)
  | .un "-" e =>
    let t ← asTy "operand of unary minus" .int e
    match t with
    | .lit (.int z) => return (.lit (.int (-z)), .int)
    | _ => return (.bin .sub (.lit (.int 0)) t, .int)
  | .un o _ => throw s!"operator {o} is not supported"
  | .bin "\\in" x s => return (← member (← infer x) s, .bool)
  | .bin "\\notin" x s => return (.not (← member (← infer x) s), .bool)
  | .bin o a b =>
    let arith (op : BOp) : M (T × Ty) := do
      return (.bin op (← asTy s!"operand of {o}" .int a) (← asTy s!"operand of {o}" .int b), .int)
    let cmp (op : BOp) : M (T × Ty) := do
      return (.bin op (← asTy s!"operand of {o}" .int a) (← asTy s!"operand of {o}" .int b), .bool)
    let logic (op : BOp) : M (T × Ty) := do
      return (.bin op (← asTy s!"operand of {o}" .bool a) (← asTy s!"operand of {o}" .bool b), .bool)
    let equal (op : BOp) : M (T × Ty) := do
      let (x, τ) ← infer a
      let (y, σ) ← infer b
      expect s!"right side of {o}" τ σ
      return (.bin op x y, .bool)
    let divisor (op : BOp) : M (T × Ty) := do
      let (t, τ) ← arith op
      match t with
      | .bin _ x d => match d.const? with
        | some (.int k) => if k > 0 then return (.bin op x (.lit (.int k)), τ)
        | _ => pure ()
      | _ => pure ()
      throw s!"the right operand of {o} must be a positive constant"
    match o with
    | "+" => arith .add | "-" => arith .sub | "*" => arith .mul
    | "\\div" => divisor .div | "%" => divisor .mod
    | "<" => cmp .lt | "<=" => cmp .le | ">" => cmp .gt | ">=" => cmp .ge
    | "=" => equal .eq | "#" => equal .ne
    | "/\\" => logic .and | "\\/" => logic .or | "=>" => logic .imp | "<=>" => logic .iff
    | _ => throw s!"operator {o} is not supported here"
  | .ite c a b =>
    let c ← asTy "IF condition" .bool c
    let (x, τ) ← infer a
    let (y, σ) ← infer b
    expect "ELSE branch" τ σ
    return (.ite c x y, τ)
  | .conj es => return (.conj (← es.mapM (asTy "conjunct" .bool)), .bool)
  | .disj es => return (.disj (← es.mapM (asTy "disjunct" .bool)), .bool)
  | .unch e => return (.conj ((← varsOf e).map fun (i, τ) =>
      .bin .eq (.var i τ true) (.var i τ false)), .bool)
  | .quant ex x d b =>
    notInScope x
    let vs ← enum d
    let τ := (vs.head?.map V.ty).getD .int
    let x' ← fresh x
    let b ← withReader (fun env => { env with loc := (x, .val (.bv x' τ) τ) :: env.loc })
      (asTy "quantifier body" .bool b)
    return (.quant ex x' τ vs b, .bool)
  | .letin [] b => infer b
  | .letin ((n, d) :: ds) b =>
    notInScope n
    let (t, τ) ← infer d
    withReader (fun env => { env with loc := (n, .val t τ) :: env.loc }) (infer (.letin ds b))
  | .set _ => throw "a set is not supported as a value"
  | .tup _ => throw "a tuple is not supported as a value"
  | .box _ | .dia _ | .boxAct .. | .fair .. => throw "temporal operator in a state or action formula"

partial def asTy (what : String) (τ : Ty) (e : E) : M T := do
  let (t, σ) ← infer e
  expect what τ σ
  return t

/-- `x \in s` as a formula, for a set expression `s`. -/
partial def member (x : T × Ty) (s : E) : M T := do
  let env ← read
  match s with
  | .bin ".." a b =>
    expect "element of a range" .int x.2
    return .range x.1 (← asTy "range bound" .int a) (← asTy "range bound" .int b)
  | .set es => return .oneOf x.1 (← es.mapM (asTy "set element" x.2))
  | .bin "\\cup" a b => return .disj [← member x a, ← member x b]
  | .bin "\\cap" a b => return .conj [← member x a, ← member x b]
  | .bin "\\" a b => return .conj [← member x a, .not (← member x b)]
  | .id "BOOLEAN" [] => expect "element of BOOLEAN" .bool x.2; return .oneOf x.1 [.lit (.bool false), .lit (.bool true)]
  | .id "STRING" [] => expect "element of STRING" .str x.2; return .lit (.bool true)
  | .id "Int" [] => expect "element of Int" .int x.2; return .lit (.bool true)
  | .id "Nat" [] => expect "element of Nat" .int x.2; return .bin .le (.lit (.int 0)) x.1
  | .id n args =>
    if env.m.consts.contains n then
      match env.consts.lookup n with
      | some (.set vs) =>
        for v in vs do expect s!"element of {n}" x.2 v.ty
        return .oneOf x.1 (vs.map .lit)
      | _ => throw s!"constant {n} is not a set"
    let some d := env.m.defs.find? (·.name == n) | throw s!"unknown set {n}"
    unless d.params.length == args.length do throw s!"{n} expects {d.params.length} arguments"
    let as ← args.mapM infer
    under n d (d.params.zip (as.map fun (t, τ) => .val t τ)) (member x)
  | _ => throw "unsupported set expression"

/-- Elements of a finite set of constants. -/
partial def enum (s : E) : M (List V) := do
  let env ← read
  let bound (e : E) : M Int := do
    match (← asTy "range bound" .int e).const? with
    | some (.int z) => return z
    | _ => throw "range bounds must be constants here"
  match s with
  | .bin ".." a b =>
    let l ← bound a
    let h ← bound b
    if (h - l + 1).toNat > rangeLimit then throw s!"range {l}..{h} is too large to enumerate"
    return (List.range (h - l + 1).toNat).map fun (i : Nat) => .int (l + i)
  | .set es =>
    let vs ← es.mapM fun e => do
      match (← infer e).1.const? with
      | some v => return v
      | none => throw "set elements must be constants here"
    if let v :: r := vs then for w in r do expect "set element" v.ty w.ty
    return vs.eraseDups
  | .bin "\\cup" a b => return ((← enum a) ++ (← enum b)).eraseDups
  | .bin "\\cap" a b => let y ← enum b; return (← enum a).filter y.contains
  | .bin "\\" a b => let y ← enum b; return (← enum a).filter (!y.contains ·)
  | .id "BOOLEAN" [] => return [.bool false, .bool true]
  | .id "Nat" [] | .id "Int" [] | .id "STRING" [] => throw "cannot enumerate an infinite set"
  | .id n args =>
    if env.m.consts.contains n then
      match env.consts.lookup n with
      | some (.set vs) => return vs.eraseDups
      | _ => throw s!"constant {n} is not a set"
    let some d := env.m.defs.find? (·.name == n) | throw s!"unknown set {n}"
    unless d.params.isEmpty && args.isEmpty do throw s!"set operator {n} with parameters is not supported"
    under n d [] enum
  | _ => throw "unsupported set expression"

/-- Variables listed by `UNCHANGED`. -/
partial def varsOf (e : E) : M (List (Nat × Ty)) := do
  let env ← read
  match e with
  | .tup es => return (← es.mapM varsOf).flatten
  | .id n [] =>
    match env.m.vars.idxOf? n with
    | some i => match env.tys[i]? with
      | some (some τ) => return [(i, τ)]
      | _ => throw s!"the type of variable {n} is not determined by Init"
    | none =>
      let some d := env.m.defs.find? (·.name == n) | throw s!"unknown variable {n}"
      under n d [] varsOf
  | _ => throw "UNCHANGED expects variables"
end

/-! ## Actions as guarded assignments -/

structure Br where
  label : String := ""
  guards : List T := []
  asgn : List (Nat × T) := []

def _root_.Tlac.V.label : V → String
  | .int z => if z < 0 then s!"m{-z}" else s!"{z}"
  | .bool b => if b then "TRUE" else "FALSE"
  | .str s => s

def branchLimit : Nat := 200000

partial def norm (t : T) (br : Br) : Except String (List Br) := do
  let assign (i : Nat) (rhs : T) : List Br :=
    if br.asgn.any (·.1 == i) then [{ br with guards := br.guards ++ [t] }]
    else [{ br with asgn := br.asgn ++ [(i, rhs)] }]
  let guard : List Br := [{ br with guards := br.guards ++ [t] }]
  let many (ts : List T) : Except String (List Br) := do
    let r := (← ts.mapM (norm · br)).flatten
    if r.length > branchLimit then throw "action expands to too many cases"
    return r
  if !t.primed then return guard
  match t with
  | .conj ts => ts.foldlM (init := [br]) fun brs t => do return (← brs.mapM (norm t)).flatten
  | .bin .and a b => norm (.conj [a, b]) br
  | .disj ts => many ts
  | .bin .or a b => many [a, b]
  | .bin .eq (.var i _ true) e => return assign i e
  | .bin .eq e (.var i _ true) => return assign i e
  | .var i _ true => return assign i (.lit (.bool true))
  | .not (.var i _ true) => return assign i (.lit (.bool false))
  | .oneOf (.var i τ true) es =>
    if br.asgn.any (·.1 == i) then return guard
    many (es.eraseDups.map fun e => .bin .eq (.var i τ true) e)
  | .range (.var i τ true) l h =>
    if br.asgn.any (·.1 == i) then return guard
    match l.const?, h.const? with
    | some (.int l), some (.int h) =>
      if (h - l + 1).toNat > rangeLimit then throw s!"range {l}..{h} is too large to enumerate"
      many ((List.range (h - l + 1).toNat).map fun (k : Nat) => .bin .eq (.var i τ true) (.lit (.int (l + k))))
    | _, _ => throw "x' \\in a..b needs constant bounds"
  | .quant true n _ d b =>
    return (← d.mapM fun v => norm (b.subst n v) { br with label := br.label ++ "_" ++ v.label }).flatten
  | .quant false n _ d b => norm (.conj (d.map (b.subst n))) br
  | .ite c a b =>
    if c.primed then throw "IF condition with primed variables around an action is not supported"
    return (← norm a { br with guards := br.guards ++ [c] }) ++ (← norm b { br with guards := br.guards ++ [.not c] })
  | _ => return guard

/-- Eliminate primes from guards and right-hand sides using the assignments. -/
def Br.resolve (vars : List String) (br : Br) : Except String Br := do
  for h : i in [0:vars.length] do
    unless br.asgn.any (·.1 == i) do throw s!"{vars[i]}' is not determined"
  let step (t : T) : T := t.map fun | .var i _ true => br.asgn.lookup i | _ => none
  let fix (t : T) : Except String T := do
    let mut t := t
    for _ in [0:vars.length + 1] do
      if t.primed then t := step t
    if t.primed then throw "primed variables depend on each other"
    return t
  -- The kernel re-checks each action's equivalence to its source, so this rewriting is not trusted.
  let asgn ← (List.range vars.length).mapM fun i => do
    let some e := br.asgn.lookup i | throw "unreachable"
    return (i, ← fix e)
  return { br with guards := ← br.guards.mapM fix, asgn }

/-! ## Whole specifications -/

structure Leaf where
  /-- Name of the Lean definition. -/
  name : String
  /-- Is it a named TLA+ operator without parameters? -/
  named : Bool
  t : T
  branches : List Br := []

structure Model where
  m : Module
  tys : Array Ty
  consts : List (String × CVal)
  initName : String
  nextName : String
  init : T
  inits : List Br
  leaves : List Leaf
  invs : List (String × T)
  constr : T
  /-- Things in the input that the output does not cover. -/
  notes : List String

partial def headName : E → Option String
  | .id n _ => some n
  | .quant true _ _ b => headName b
  | _ => none

/-- Disjuncts of `Next`. `\E x \in S : A \/ B` is split into two disjuncts so that each keeps its
operator's name. -/
partial def disjuncts (m : Module) : E → List E
  | .bin "\\/" a b => disjuncts m a ++ disjuncts m b
  | .disj es => (es.map (disjuncts m)).flatten
  | .quant true x d b => (disjuncts m b).map (.quant true x d ·)
  | e => [e]

partial def conjuncts : E → List E
  | .bin "/\\" a b => conjuncts a ++ conjuncts b
  | .conj es => (es.map conjuncts).flatten
  | e => [e]

partial def hasTemporal : E → Bool
  | .box _ | .dia _ | .boxAct .. | .fair .. => true
  | .bin o a b => o == "~>" || hasTemporal a || hasTemporal b
  | .conj es | .disj es => es.any hasTemporal
  | .un _ e => hasTemporal e
  | _ => false

def knownExt : List String := ["Integers", "Naturals", "TLC", "Sequences", "FiniteSets"]

def elabModel (m : Module) (cfg : Cfg) (extraInvs strengthen : List String) : Except String Model := do
  for x in m.ext do unless knownExt.contains x do throw s!"EXTENDS {x} is not supported"
  if m.vars.isEmpty then throw "the module declares no variables"
  if (m.vars ++ m.consts ++ m.defs.map (·.name)).eraseDups.length != m.vars.length + m.consts.length + m.defs.length then
    throw "a name is declared twice"
  for (c, _) in cfg.consts do
    unless m.consts.contains c do throw s!"cfg assigns {c}, which is not a CONSTANT"
  let mut notes : List String := []
  let body (n : String) : Except String E :=
    match m.defs.find? (·.name == n) with
    | some d => if d.params.isEmpty then d.body.mapError (s!"{n}: " ++ ·) else .error s!"{n} takes parameters"
    | none => .error s!"{n} is not defined"
  -- SPECIFICATION
  let (initName, nextName) ← match cfg.spec, cfg.init, cfg.next with
    | some sp, _, _ => do
      let mut i := none
      let mut n := none
      for c in conjuncts (← body sp) do
        match c with
        | .boxAct (.id a []) sub =>
          if n.isSome then throw s!"{sp}: more than one [][Next]_vars conjunct"
          n := some a
          let env : Env := { m, consts := cfg.consts, models := cfg.models, tys := m.vars.toArray.map fun _ => some .int }
          let (vs, _) ← ((varsOf sub).run env).run []
          unless (List.range m.vars.length).all fun k => vs.any (·.1 == k) do
            throw s!"{sp}: the subscript of [][{a}] must list every variable"
        | .fair .. => notes := notes ++ [s!"fairness in {sp} is ignored; it only matters for liveness"]
        | .id a [] =>
          if hasTemporal (← body a) then throw s!"{sp}: unsupported temporal conjunct {a}"
          if i.isSome then throw s!"{sp}: more than one initial predicate"
          i := some a
        | _ => throw s!"{sp} must have the form Init /\\ [][Next]_vars /\\ fairness, with named Init and Next"
      match i, n with
      | some i₀, some n₀ => pure (i₀, n₀)
      | _, _ => throw s!"{sp} must have the form Init /\\ [][Next]_vars"
    | none, some i, some n => pure (i, n)
    | _, _, _ => throw "cfg needs SPECIFICATION, or INIT and NEXT"
  -- types, from Init
  let mut tys : Array (Option Ty) := m.vars.toArray.map fun _ => none
  let rec flat (fuel : Nat) (e : E) : List E :=
    match fuel with
    | 0 => [e]
    | f + 1 => (conjuncts e).flatMap fun e => match e with
      | .id n [] => match body n with | .ok b => flat f b | _ => [e]
      | _ => [e]
  let initConj := flat 20 (← body initName)
  for _ in m.vars do
    for c in initConj do
      let env : Env := { m, consts := cfg.consts, models := cfg.models, tys }
      let ty? : Option (String × Ty) := match c with
        | .bin "=" (.id x []) e => ((infer e).run env).run [] |>.toOption |>.map fun ((_, τ), _) => (x, τ)
        | .bin "\\in" (.id x []) s =>
          ([Ty.int, .bool, .str].find? fun τ => (((member (.lit (.int 0), τ) s).run env).run []).isOk).map (x, ·)
        | .id x [] => some (x, .bool)
        | .un "~" (.id x []) => some (x, .bool)
        | _ => none
      if let some (x, τ) := ty? then
        if let some i := m.vars.idxOf? x then
          if tys[i]! == none then tys := tys.set! i (some τ)
  for h : i in [0:m.vars.length] do
    if tys[i]! == none then
      throw s!"cannot infer the type of {m.vars[i]} from {initName}; it must contain '{m.vars[i]} = e' or '{m.vars[i]} \\in S' of integer, boolean or string type"
  let env : Env := { m, consts := cfg.consts, models := cfg.models, tys }
  let prop (n : String) (e : E) : Except String T := do
    let (t, _) ← ((asTy n .bool e).run env).run []
    return t
  let stateProp (n : String) : Except String T := do
    let t ← (prop n (.id n []))
    if t.primed then throw s!"{n} must be a state predicate"
    return t
  for a in m.assumes do
    match (← prop "ASSUME" a).const? with
    | some (.bool true) => pure ()
    | some _ => throw "an ASSUME is false for the cfg's constants"
    | none => throw "an ASSUME could not be evaluated"
  let init ← stateProp initName
  let cases (what : String) (t : T) : Except String (List Br) :=
    (do (← norm t {}).mapM (Br.resolve m.vars) : Except String (List Br)).mapError (s!"{what}: " ++ ·)
  let inits ← cases initName init.prime
  let inits := inits.filter fun b => (T.conj b.guards).const? == some (.bool true)
  if inits.isEmpty then throw s!"{initName} has no solutions"
  -- actions
  let mut leaves : List Leaf := []
  for (e, k) in (disjuncts m (← body nextName)).zipIdx do
    let named := match e with | .id n [] => m.defs.any (·.name == n) | _ => false
    let name := if named then (headName e).getD "" else s!"{(headName e).getD nextName}_{k + 1}"
    if leaves.any (·.name == name) then
      if named then continue
      throw s!"duplicate action name {name}"
    let t ← prop name e
    let brs ← cases name t
    let base := (headName e).getD name
    let brs := brs.map fun b => { b with label := base ++ b.label }
    leaves := leaves ++ [{ name, named, t, branches := brs }]
  -- unique branch labels
  let labels := leaves.flatMap (·.branches.map (·.label))
  let unique (b : Br) (i : Nat) : Br :=
    if labels.count (b.label) > 1 then { b with label := s!"{b.label}_c{i + 1}" } else b
  leaves := leaves.map fun l => { l with branches := l.branches.mapIdx fun i b => unique b i }
  let invNames := (cfg.invs ++ extraInvs ++ strengthen).eraseDups
  let invs ← invNames.mapM fun n => do return (n, ← stateProp n)
  if invs.isEmpty then notes := notes ++ ["no invariants were requested; only type safety is proved"]
  for p in cfg.props do notes := notes ++ [s!"PROPERTY {p} is temporal and is NOT proved"]
  let constr ← cfg.constraints.mapM stateProp
  unless constr.isEmpty do
    notes := notes ++ [s!"CONSTRAINT {", ".intercalate cfg.constraints} only bounds testing; theorems hold without it"]
  return { m, tys := tys.map (·.getD .int), consts := cfg.consts, initName, nextName, init, inits,
           leaves, invs, constr := .conj constr, notes }

end Tlac.Front
