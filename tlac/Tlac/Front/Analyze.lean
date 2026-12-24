import Tlac.Front.Elab
/-!
# Guessing `TypeOK`

Computes, per variable, the set of strings it can hold or an integer interval. The result is only a
*candidate* invariant: a wrong guess makes the generated proof fail, never makes it unsound.
-/
namespace Tlac.Front

structure Iv where
  lo : Option Int
  hi : Option Int
deriving BEq, Repr, Inhabited

def Iv.top : Iv := ⟨none, none⟩
def optMin (a b : Option Int) : Option Int := do return min (← a) (← b)
def optMax (a b : Option Int) : Option Int := do return max (← a) (← b)
def Iv.join (a b : Iv) : Iv := ⟨optMin a.lo b.lo, optMax a.hi b.hi⟩
def Iv.empty (a : Iv) : Bool := match a.lo, a.hi with | some l, some h => l > h | _, _ => false
def tighterLo (a b : Option Int) : Option Int := match a, b with | some x, some y => some (max x y) | none, y => y | x, none => x
def tighterHi (a b : Option Int) : Option Int := match a, b with | some x, some y => some (min x y) | none, y => y | x, none => x
def Iv.meet (a b : Iv) : Iv := ⟨tighterLo a.lo b.lo, tighterHi a.hi b.hi⟩

abbrev Box := Array Iv

/-- Refine a box by a condition known to be `want`. -/
partial def refine (iv : Box → T → Iv) (b : Box) (c : T) (want : Bool := true) : Box :=
  let go (b : Box) (c : T) (want : Bool := true) : Box := refine iv b c want
  let cut (b : Box) (t : T) (i : Iv) : Box :=
    match t with
    | .var k .int _ => b.modify k (·.meet i)
    | _ => b
  let le (x y : T) (d : Int) (b : Box) : Box :=   -- x + d ≤ y
    let ix := iv b x
    let iy := iv b y
    cut (cut b x ⟨none, iy.hi.map (· - d)⟩) y ⟨ix.lo.map (· + d), none⟩
  let ne (x y : T) (b : Box) : Box :=
    let i := iv b x
    match (iv b y) with
    | ⟨some l, some h⟩ =>
      if l != h then b
      else if i.lo == some l then cut b x ⟨some (l + 1), none⟩
      else if i.hi == some l then cut b x ⟨none, some (l - 1)⟩ else b
    | _ => b
  let eq (x y : T) (b : Box) : Box := cut (cut b x (iv b y)) y (iv b x)
  let either (b1 b2 : Box) : Box := (b1.zip b2).map fun (x, y) => if x.empty then y else if y.empty then x else x.join y
  match c, want with
  | .not a, w => go b a (!w)
  | .conj ts, true => ts.foldl (fun b t => go b t) b
  | .bin .and x y, true => go (go b x) y
  | .bin .or x y, false => go (go b x false) y false
  | .disj ts, false => ts.foldl (fun b t => go b t false) b
  | .bin .or x y, true => either (go b x) (go b y)
  | .bin .lt x y, true | .bin .ge x y, false => le x y 1 b
  | .bin .le x y, true | .bin .gt x y, false => le x y 0 b
  | .bin .gt x y, true | .bin .le x y, false => le y x 1 b
  | .bin .ge x y, true | .bin .lt x y, false => le y x 0 b
  | .bin .eq x y, true | .bin .ne x y, false => eq x y b
  | .bin .eq x y, false | .bin .ne x y, true => ne x y b
  | .range x l h, true => le x h 0 (le l x 0 b)
  | _, _ => b

partial def ivOf (b : Box) (t : T) : Iv :=
  let g := ivOf b
  match t with
  | .lit (.int z) | .cst _ (.int z) => ⟨some z, some z⟩
  | .var k .int _ => b.getD k .top
  | .bin .add x y =>
    let (x, y) := (g x, g y)
    ⟨do return (← x.lo) + (← y.lo), do return (← x.hi) + (← y.hi)⟩
  | .bin .sub x y =>
    let (x, y) := (g x, g y)
    ⟨do return (← x.lo) - (← y.hi), do return (← x.hi) - (← y.lo)⟩
  | .bin .mul x y => match g x, g y with
    | ⟨some a, some b⟩, ⟨some c, some d⟩ =>
      let ps := [a * c, a * d, b * c, b * d]
      ⟨ps.min?, ps.max?⟩
    | _, _ => .top
  | .bin .div x y => match g x, g y with
    | x, ⟨some k, _⟩ => ⟨x.lo.map (· / k), x.hi.map (· / k)⟩
    | _, _ => .top
  | .bin .mod _ y => match g y with
    | ⟨some k, _⟩ => ⟨some 0, some (k - 1)⟩
    | _ => .top
  | .ite c x y =>
    let b1 := refine ivOf b c
    let b2 := refine ivOf b c false
    if b1.any Iv.empty then ivOf b2 y
    else if b2.any Iv.empty then ivOf b1 x
    else (ivOf b1 x).join (ivOf b2 y)
  | _ => .top

partial def literals (t : T) : List Int :=
  let go := literals
  match t with
    | .lit (.int z) | .cst _ (.int z) => [z]
    | .lit _ | .cst .. | .var .. | .bv .. => []
    | .bin _ a b => go a ++ go b
    | .not a => go a
    | .ite c a b => go c ++ go a ++ go b
    | .conj ts | .disj ts => ts.flatMap go
    | .range x l h => go x ++ go l ++ go h
    | .oneOf x xs => go x ++ xs.flatMap go
    | .quant _ _ _ d b => d.filterMap (fun | .int z => some z | _ => none) ++ go b

/-- Interval per variable (meaningful for integers), by iteration with widening to nearby literals. -/
def intervals (md : Model) : Array Iv := Id.run do
  let n := md.tys.size
  let start := md.inits.map fun b => (Array.range n).map fun i =>
    match (b.asgn.lookup i).bind T.const? with | some (.int z) => (⟨some z, some z⟩ : Iv) | _ => .top
  let some h := start.head? | return .replicate n .top
  let mut box : Box := start.foldl (fun a b => (a.zip b).map fun (x, y) => x.join y) h
  let brs := md.leaves.flatMap (·.branches)
  let lits := (md.leaves.flatMap (literals ·.t)).flatMap fun z => [z - 1, z, z + 1]
  for round in [0:60] do
    let mut nxt := box
    for b in brs do
      let r := b.guards.foldl (refine ivOf · ·) box
      if r.any Iv.empty then continue
      for (i, e) in b.asgn do
        if md.tys[i]! == .int then nxt := nxt.modify i (·.join (ivOf r e))
    if nxt == box then return box
    if round ≥ 3 then
      let widen (old new : Iv) : Iv :=
        { lo := if old.lo == new.lo then new.lo else new.lo.bind fun z =>
            if round ≥ 30 then none else (lits.filter (· ≤ z)).max?
          hi := if old.hi == new.hi then new.hi else new.hi.bind fun z =>
            if round ≥ 30 then none else (lits.filter (· ≥ z)).min? }
      nxt := (box.zip nxt).map fun (a, b) => widen a b
    box := nxt
  return .replicate n .top

/-- Strings each variable can hold. -/
def stringSets (md : Model) : Array (List String) := Id.run do
  let n := md.tys.size
  let mut sets : Array (List String) := .replicate n []
  let rec strs (sets : Array (List String)) (fuel : Nat) (t : T) : List String := match fuel with
    | 0 => []
    | f + 1 => match t with
      | .lit (.str s) | .cst _ (.str s) => [s]
      | .var k .str _ => sets.getD k []
      | .ite _ a b => strs sets f a ++ strs sets f b
      | _ => []
  for b in md.inits do
    for (i, e) in b.asgn do
      if md.tys[i]! == .str then sets := sets.modify i fun l => (l ++ strs sets 50 e).eraseDups
  repeat
    let mut nxt := sets
    for b in md.leaves.flatMap (·.branches) do
      for (i, e) in b.asgn do
        if md.tys[i]! == .str then nxt := nxt.modify i fun l => (l ++ strs sets 50 e).eraseDups
    if nxt == sets then break
    sets := nxt
  return sets

end Tlac.Front
