import Tlac.Front.Syntax
/-! # Lexer and layout-aware parser for the supported TLA+ subset (untrusted) -/
namespace Tlac.Front

inductive TK | id (s : String) | num (n : Nat) | str (s : String) | op (s : String)
deriving BEq, Repr, Inhabited

structure Tok where
  k : TK
  col : Nat
  line : Nat
deriving Inhabited

/-- Longest first. The first two rows are TLA+ tokens outside the subset; lexing them keeps, say,
`--1` from being read as two minus signs. -/
def symbols : List String :=
  ["-+->", "::=", "...", ":=", ":>", "|-", "|=", "-|", "=|", "--", "++", "**", "%%", "##", "&&", "||",
   "^^", "^+", "^*", "^#", "!!", "??", "@@", "//", "$$", "<:",
   "<=>", "|->", "==", "=>", "=<", "/\\", "\\/", "<<", ">>", "<=", ">=", "~>", "/=", "->", "<-",
   "..", "[]", "<>", "]_", "=", "~", "#", "(", ")", "[", "]", "{", "}", ",", ":", "'", "+", "-",
   "*", "%", "<", ">", "!", "@", "^", "&", "|", ";", ".", "$", "/", "?", "\\"]

def isIdc (c : Char) : Bool := c.isAlphanum || c == '_'

partial def lex (src : String) : Except String (Array Tok) := do
  let cs := src.toList.toArray
  let at_ (i : Nat) : Char := cs.getD i '\x00'
  let rec spanEnd (p : Char → Bool) (i : Nat) : Nat :=
    if i < cs.size && p (at_ i) then spanEnd p (i + 1) else i
  let sub (i j : Nat) : String := String.ofList (cs.extract i j).toList
  let rec go (i line bol : Nat) (out : Array Tok) : Except String (Array Tok) := do
    if i ≥ cs.size then return out
    let c := at_ i
    let mk (k : TK) : Tok := { k, col := i - bol + 1, line }
    if c == '\n' then go (i + 1) (line + 1) (i + 1) out
    else if c == '\t' then throw s!"line {line}: tab character; TLA+ layout is column-sensitive, use spaces"
    else if c.isWhitespace then go (i + 1) line bol out
    else if c == '\\' && at_ (i + 1) == '*' then go (spanEnd (· != '\n') i) line bol out
    else if c == '(' && at_ (i + 1) == '*' then
      let rec skip (i line bol depth : Nat) : Except String (Nat × Nat × Nat) := do
        if i ≥ cs.size then throw "unterminated comment"
        if at_ i == '(' && at_ (i + 1) == '*' then skip (i + 2) line bol (depth + 1)
        else if at_ i == '*' && at_ (i + 1) == ')' then
          if depth == 1 then return (i + 2, line, bol) else skip (i + 2) line bol (depth - 1)
        else if at_ i == '\n' then skip (i + 1) (line + 1) (i + 1) depth
        else skip (i + 1) line bol depth
      let (i, line, bol) ← skip (i + 2) line bol 1
      go i line bol out
    else if c == '"' then
      let j := spanEnd (fun c => c != '"' && c != '\n') (i + 1)
      if at_ j != '"' then throw s!"line {line}: unterminated string"
      let s := sub (i + 1) j
      if s.any (· == '\\') then throw s!"line {line}: string escapes are not supported"
      go (j + 1) line bol (out.push (mk (.str s)))
    else if (c == '-' || c == '=') && spanEnd (· == c) i - i ≥ 4 then
      go (spanEnd (· == c) i) line bol (out.push (mk (.op (if c == '-' then "----" else "===="))))
    else if isIdc c then
      let j := spanEnd isIdc i
      let w := sub i j
      if w.all Char.isDigit then go j line bol (out.push (mk (.num w.toNat!)))
      else go j line bol (out.push (mk (.id w)))
    else if c == '\\' && (at_ (i + 1)).isAlpha then
      let j := spanEnd Char.isAlpha (i + 1)
      go j line bol (out.push (mk (.op (sub i j))))
    else
      match symbols.find? (fun s => sub i (i + s.length) == s) with
      | some s => go (i + s.length) line bol (out.push (mk (.op s)))
      | none => throw s!"line {line}: unexpected character '{c}'"
  go 0 1 0 #[]

structure PS where
  toks : Array Tok
  pos : Nat := 0
  /-- Column of the innermost enclosing junction list. Tokens at or left of it end the item. -/
  lim : Nat := 0

abbrev P := StateT PS (Except String)

def peek : P (Option Tok) := do
  let s ← get
  return (s.toks[s.pos]?).filter (·.col > s.lim)

def adv : P Unit := modify fun s => { s with pos := s.pos + 1 }

def fail {α} (msg : String) : P α := do
  let s ← get
  let l := (s.toks[s.pos]? <|> s.toks.back?).map (·.line) |>.getD 0
  throw s!"line {l}: {msg}"

def isOp (o : String) : P Bool := return (← peek).any (·.k == .op o)
def eat (o : String) : P Bool := do if ← isOp o then adv; return true else return false
def need (o : String) : P Unit := do unless ← eat o do fail s!"expected '{o}'"
def eatId (w : String) : P Bool := do
  if (← peek).any (·.k == .id w) then adv; return true else return false
def needId (w : String) : P Unit := do unless ← eatId w do fail s!"expected {w}"
def ident : P String := do
  match ← peek with
  | some { k := .id n, .. } => adv; return n
  | _ => fail "expected an identifier"

/-- An operator's canonical name, precedence *range* and associativity, from the table in
"Specifying Systems", section 15.2.1. Operators whose ranges overlap may not be mixed without
parentheses; SANY rejects that, and so do we. -/
structure Opr where
  name : String
  lo : Nat
  hi : Nat
  assoc : Bool := false

def infixOf : String → Option Opr
  | "=>" => some ⟨"=>", 1, 1, false⟩
  | "<=>" | "\\equiv" => some ⟨"<=>", 2, 2, false⟩ | "~>" => some ⟨"~>", 2, 2, false⟩
  | "/\\" | "\\land" => some ⟨"/\\", 3, 3, true⟩ | "\\/" | "\\lor" => some ⟨"\\/", 3, 3, true⟩
  | "=" => some ⟨"=", 5, 5, false⟩ | "#" | "/=" => some ⟨"#", 5, 5, false⟩
  | "<" => some ⟨"<", 5, 5, false⟩ | ">" => some ⟨">", 5, 5, false⟩
  | "<=" | "=<" | "\\leq" => some ⟨"<=", 5, 5, false⟩ | ">=" | "\\geq" => some ⟨">=", 5, 5, false⟩
  | "\\in" => some ⟨"\\in", 5, 5, false⟩ | "\\notin" => some ⟨"\\notin", 5, 5, false⟩
  | "\\cup" | "\\union" => some ⟨"\\cup", 8, 8, true⟩
  | "\\cap" | "\\intersect" => some ⟨"\\cap", 8, 8, true⟩ | "\\" => some ⟨"\\", 8, 8, false⟩
  | ".." => some ⟨"..", 9, 9, false⟩
  | "+" => some ⟨"+", 10, 10, true⟩ | "-" => some ⟨"-", 11, 11, true⟩ | "%" => some ⟨"%", 10, 11, false⟩
  | "*" => some ⟨"*", 13, 13, true⟩ | "\\div" => some ⟨"\\div", 13, 13, false⟩
  | _ => none

def opNot : Opr := ⟨"~", 4, 4, false⟩
def opNeg : Opr := ⟨"unary -", 12, 12, false⟩
def opTemporal (n : String) : Opr := ⟨n, 4, 15, false⟩

mutual
/-- `ctx` is the operator whose right operand is being parsed. -/
partial def expr (ctx : Option Opr := none) : P E := do
  let mut lhs ← prefix_ ctx
  repeat
    let some { k := .op o, .. } ← peek | break
    let some r := infixOf o | break
    if let some l := ctx then
      if r.hi < l.lo || (r.name == l.name && l.assoc) then break
      unless r.lo > l.hi do
        fail s!"precedence conflict between '{l.name}' and '{r.name}'; add parentheses"
    adv
    lhs := .bin r.name lhs (← expr r)
  return lhs

partial def prefix_ (ctx : Option Opr) : P E := do
  let some t ← peek | fail "unexpected end of expression"
  -- `a * -b` and `a = ~b` need parentheses in TLA+.
  let pre : Opr → P Unit := fun r => do
    if let some l := ctx then
      unless r.lo > l.hi || r.name == l.name do
        fail s!"precedence conflict between '{l.name}' and '{r.name}'; add parentheses"
  match t.k with
  | .op "/\\" | .op "\\/" =>
    let lim := (← get).lim
    let mut items := #[]
    repeat
      let some u ← peek | break
      unless u.k == t.k && u.col == t.col do break
      adv
      modify ({ · with lim := t.col })
      items := items.push (← expr)
      modify ({ · with lim })
    return if t.k == .op "/\\" then .conj items.toList else .disj items.toList
  | .op "~" | .op "\\lnot" | .op "\\neg" => pre opNot; adv; return .un "~" (← expr opNot)
  | .op "-" => pre opNeg; adv; return .un "-" (← expr opNeg)
  | .op "[]" =>
    pre (opTemporal "[]"); adv
    if ← eat "[" then
      let a ← expr
      need "]_"
      return .boxAct a (← postfix_)
    return .box (← expr (opTemporal "[]"))
  | .op "<>" => pre (opTemporal "<>"); adv; return .dia (← expr (opTemporal "<>"))
  | .op "\\E" | .op "\\A" =>
    adv
    let mut bs : Array (String × E) := #[]
    repeat
      let mut xs := #[← ident]
      while ← eat "," do xs := xs.push (← ident)
      need "\\in"
      let d ← expr (infixOf "\\in")
      bs := bs ++ xs.map (·, d)
      unless ← eat "," do break
    need ":"
    let b ← expr
    return bs.foldr (fun (x, d) b => .quant (t.k == .op "\\E") x d b) b
  | .id "IF" =>
    adv
    let c ← expr; needId "THEN"
    let a ← expr; needId "ELSE"
    return .ite c a (← expr)
  | .id "LET" =>
    adv
    let mut ds := #[]
    repeat
      let n ← ident
      if ← isOp "(" then fail "LET operators with parameters are not supported"
      need "=="
      ds := ds.push (n, ← expr)
      if ← eatId "IN" then break
    return .letin ds.toList (← expr)
  | .id "UNCHANGED" => adv; return .unch (← postfix_)
  | .id w =>
    if ["CASE", "CHOOSE", "ENABLED", "SUBSET", "UNION", "DOMAIN", "LAMBDA"].contains w then
      fail s!"{w} is not supported"
    postfix_
  | _ => postfix_

partial def postfix_ : P E := do
  let mut e ← atom
  repeat
    if ← eat "'" then e := .prime e
    else if ← isOp "[" then fail "function application is not supported"
    else if ← isOp "." then fail "records are not supported"
    else if ← isOp "!" then fail "module instances are not supported"
    else break
  return e

partial def commaUntil (close : String) : P (List E) := do
  if ← eat close then return []
  let mut es := #[← expr]
  while ← eat "," do es := es.push (← expr)
  need close
  return es.toList

partial def atom : P E := do
  let some t ← peek | fail "unexpected end of expression"
  match t.k with
  | .num n => adv; return .num n
  | .str s => adv; return .str s
  | .op "(" => adv; let lim := (← get).lim; let e ← expr; modify ({ · with lim }); need ")"; return e
  | .op "{" =>
    adv
    if ← eat "}" then return .set []
    let e ← expr
    if ← isOp ":" then fail "set comprehensions are not supported"
    if ← eat "}" then return .set [e]
    need ","
    return .set (e :: (← commaUntil "}"))
  | .op "<<" => adv; return .tup (← commaUntil ">>")
  | .op "[" => fail "functions and records are not supported"
  | .id "TRUE" => adv; return .bool true
  | .id "FALSE" => adv; return .bool false
  | .id w =>
    adv
    if w.startsWith "WF_" || w.startsWith "SF_" then
      let rest := (w.drop 3).toString
      let sub ← if rest.isEmpty then atom else pure (.id rest [])
      need "("
      let a ← expr
      need ")"
      return .fair (w.startsWith "SF_") sub a
    let args ← if ← eat "(" then commaUntil ")" else pure []
    return .id w args
  | .op o => fail s!"unexpected '{o}'"
end

def keywords : List String :=
  ["EXTENDS", "VARIABLE", "VARIABLES", "CONSTANT", "CONSTANTS", "ASSUME", "ASSUMPTION", "AXIOM",
   "THEOREM", "LEMMA", "PROPOSITION", "COROLLARY", "LOCAL", "INSTANCE", "RECURSIVE"]

/-- Does a top-level unit start at token `i`? -/
def unitStart (ts : Array Tok) (i : Nat) : Bool := Id.run do
  match ts[i]?.map Tok.k with
  | some (.op "----") | some (.op "====") => return true
  | some (.id n) =>
    if keywords.contains n then return true
    match ts[i + 1]?.map Tok.k with
    | some (.op "==") => return true
    | some (.op "(") =>
      let mut j := i + 2
      while (match ts[j]?.map Tok.k with | some (.id _) | some (.op ",") => true | _ => false) do j := j + 1
      return ts[j]?.any (·.k == .op ")") && ts[j + 1]?.any (·.k == .op "==")
    | _ => return false
  | _ => return false

partial def splitUnits (ts : Array Tok) : Array (Array Tok) :=
  let rec go (i depth : Nat) (cur : Array Tok) (out : Array (Array Tok)) : Array (Array Tok) :=
    match ts[i]? with
    | none => out.push cur
    | some t =>
      let depth' := if t.k == .id "LET" then depth + 1 else if t.k == .id "IN" then depth - 1 else depth
      if depth == 0 && unitStart ts i then go (i + 1) depth' #[t] (out.push cur)
      else go (i + 1) depth' (cur.push t) out
  (go 0 0 #[] #[]).filter (!·.isEmpty)

def wholeExpr (ts : Array Tok) : Except String E :=
  let p : P E := do
    let e ← expr
    let s ← get
    if s.pos < s.toks.size then fail "unexpected token after expression"
    return e
  (p.run { toks := ts }).map (·.1)

def nameList (ts : Array Tok) : Except String (List String) := do
  let mut out := #[]
  for h : i in [0:ts.size] do
    match ts[i].k with
    | .id n => if i % 2 == 0 then out := out.push n else throw s!"line {ts[i].line}: expected ','"
    | .op "," => if i % 2 == 0 then throw s!"line {ts[i].line}: expected a name"
    | _ => throw s!"line {ts[i].line}: expected a list of plain names"
  return out.toList

/-- Unquoted names on the value side of cfg assignments. -/
partial def modelNames : List TK → List String
  | .op "=" :: .id n :: r => go n (modelNames r)
  | .op "{" :: .id n :: r => go n (modelNames (.op "," :: r))
  | .op "," :: .id n :: r => go n (modelNames r)
  | _ :: r => modelNames r
  | [] => []
where go (n : String) (r : List String) := if n == "TRUE" || n == "FALSE" then r else n :: r

def parseModule (src : String) : Except String Module := do
  -- Text before the module header is commentary.
  let lines := src.splitOn "\n"
  let k := lines.findIdx fun l => l.trimAscii.toString.startsWith "----" && (l.splitOn "MODULE").length > 1
  let src := "\n".intercalate (lines.mapIdx fun i l => if i < k then "" else l)
  let ts ← lex src
  let some (TK.id name) := ts[2]?.map Tok.k | throw "missing '---- MODULE Name ----' header"
  unless ts[0]?.any (·.k == .op "----") && ts[1]?.any (·.k == .id "MODULE") do
    throw "missing '---- MODULE Name ----' header"
  let some stop := ts.findIdx? (·.k == .op "====") | throw "missing '====' at end of module"
  let mut m : Module := { name }
  for u in splitUnits (ts.extract 4 stop) do
    let some hd := u[0]? | continue
    let rest := u.extract 1 u.size
    match hd.k with
    | .op "----" => unless rest.isEmpty do throw s!"line {hd.line}: unexpected text after separator"
    | .id "EXTENDS" => m := { m with ext := m.ext ++ (← nameList rest) }
    | .id "VARIABLE" | .id "VARIABLES" => m := { m with vars := m.vars ++ (← nameList rest) }
    | .id "CONSTANT" | .id "CONSTANTS" => m := { m with consts := m.consts ++ (← nameList rest) }
    | .id "ASSUME" | .id "ASSUMPTION" | .id "AXIOM" => m := { m with assumes := m.assumes ++ [← wholeExpr rest] }
    | .id "THEOREM" | .id "LEMMA" | .id "PROPOSITION" | .id "COROLLARY" => pure ()
    | .id "LOCAL" => throw s!"line {hd.line}: LOCAL is not supported"
    | .id "INSTANCE" | .id "RECURSIVE" => throw s!"line {hd.line}: INSTANCE/RECURSIVE are not supported"
    | .id n =>
      let some i := u.findIdx? (·.k == .op "==") | throw s!"line {hd.line}: expected a definition"
      let params ← if i == 1 then pure [] else nameList (u.extract 2 (i - 1))
      if m.defs.any (·.name == n) then throw s!"line {hd.line}: {n} is defined twice"
      m := { m with defs := m.defs ++ [{ name := n, params, body := wholeExpr (u.extract (i + 1) u.size), line := hd.line }] }
    | _ => throw s!"line {hd.line}: unexpected token at top level"
  return m

def cfgKeys : List String :=
  ["SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES",
   "CONSTRAINT", "CONSTRAINTS", "CONSTANT", "CONSTANTS", "CHECK_DEADLOCK"]

def cfgVal (ts : List TK) : Except String (V × List TK) :=
  match ts with
  | .num n :: r => .ok (.int n, r)
  | .op "-" :: .num n :: r => .ok (.int (-n), r)
  | .str s :: r => .ok (.str s, r)
  | .id "TRUE" :: r => .ok (.bool true, r)
  | .id "FALSE" :: r => .ok (.bool false, r)
  | .id n :: r => .ok (.str n, r)   -- model value; see `modelNames`
  | _ => .error "cfg: expected a constant value"

partial def parseCfg (src : String) : Except String Cfg := do
  let ts := (← lex src).toList.map (·.k)
  let rec names (ts : List TK) (acc : List String) : List String × List TK :=
    match ts with
    | .id n :: r => if cfgKeys.contains n then (acc, ts) else names r (acc ++ [n])
    | _ => (acc, ts)
  let rec elems (ts : List TK) (acc : List V) : Except String (List V × List TK) := do
    match ts with
    | .op "}" :: r => return (acc, r)
    | .op "," :: r => elems r acc
    | _ => let (v, r) ← cfgVal ts; elems r (acc ++ [v])
  let rec consts (ts : List TK) (c : Cfg) : Except String (Cfg × List TK) := do
    match ts with
    | .id _ :: .op "<-" :: _ => throw "cfg: '<-' substitution is not supported"
    | .id n :: .op "=" :: .op "{" :: r =>
      let (vs, r) ← elems r []
      consts r { c with consts := c.consts ++ [(n, .set vs)] }
    | .id n :: .op "=" :: r =>
      let (v, r) ← cfgVal r
      consts r { c with consts := c.consts ++ [(n, .v v)] }
    | _ => return (c, ts)
  let one (ns : List String) (k : String) : Except String String :=
    match ns with | [n] => .ok n | _ => .error s!"cfg: {k} expects one name"
  let rec go (ts : List TK) (c : Cfg) : Except String Cfg := do
    match ts with
    | [] => return c
    | .id k :: r =>
      if k == "CONSTANT" || k == "CONSTANTS" then
        let (c, r) ← consts r c
        go r c
      else
        let (ns, r) := names r []
        match k with
        | "SPECIFICATION" => go r { c with spec := some (← one ns k) }
        | "INIT" => go r { c with init := some (← one ns k) }
        | "NEXT" => go r { c with next := some (← one ns k) }
        | "INVARIANT" | "INVARIANTS" => go r { c with invs := c.invs ++ ns }
        | "PROPERTY" | "PROPERTIES" => go r { c with props := c.props ++ ns }
        | "CONSTRAINT" | "CONSTRAINTS" => go r { c with constraints := c.constraints ++ ns }
        | "CHECK_DEADLOCK" => go r c
        | _ => throw s!"cfg: unsupported section {k}"
    | _ => throw "cfg: syntax error"
  let models := (modelNames ts).eraseDups
  for t in ts do
    if let .str s := t then
      if models.contains s then throw s!"string \"{s}\" collides with the model value {s}"
  go ts { models }

end Tlac.Front
