import Tlac.Explore
/-! # Surface syntax and the typed intermediate tree -/
namespace Tlac.Front

/-- Parsed TLA+ expression, untyped. -/
inductive E
  | num (z : Int) | bool (b : Bool) | str (s : String)
  | id (n : String) (args : List E)
  | prime (e : E)
  | un (op : String) (e : E)
  | bin (op : String) (a b : E)
  | ite (c a b : E)
  | conj (es : List E) | disj (es : List E)
  | set (es : List E) | tup (es : List E)
  | unch (e : E)
  | quant (ex : Bool) (x : String) (dom body : E)
  | letin (ds : List (String × E)) (body : E)
  | box (e : E) | dia (e : E)
  | boxAct (a sub : E)
  | fair (strong : Bool) (sub act : E)
deriving Repr, Inhabited

structure Def where
  name : String
  params : List String
  /-- Kept as an error when the body is outside the supported syntax: only *using* it is fatal. -/
  body : Except String E
  line : Nat

structure Module where
  name : String
  ext : List String := []
  consts : List String := []
  vars : List String := []
  defs : List Def := []
  assumes : List E := []


inductive CVal | v (x : V) | set (xs : List V)
deriving Repr

structure Cfg where
  spec : Option String := none
  init : Option String := none
  next : Option String := none
  invs : List String := []
  props : List String := []
  constraints : List String := []
  consts : List (String × CVal) := []
  /-- Names used as model values; each is represented by the string of the same name. -/
  models : List String := []

inductive BOp | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge | and | or | imp | iff
deriving BEq, Repr

/-- Typed tree: definitions inlined, sets reduced to membership tests. -/
inductive T
  | lit (v : V)
  | cst (n : String) (v : V)
  | var (i : Nat) (τ : Ty) (primed : Bool)
  | bv (n : String) (τ : Ty)
  | bin (op : BOp) (a b : T)
  | not (a : T)
  | ite (c a b : T)
  | conj (ts : List T) | disj (ts : List T)
  | range (x lo hi : T)
  | oneOf (x : T) (xs : List T)
  | quant (ex : Bool) (n : String) (τ : Ty) (dom : List V) (body : T)
deriving BEq, Repr, Inhabited

end Tlac.Front
