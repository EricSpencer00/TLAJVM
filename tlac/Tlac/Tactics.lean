import Tlac.Bounds
/-! # Proof scripts used by generated modules -/
namespace Tlac
open Lean

/-- Inductiveness of an invariant across one action: unfold, then decide by congruence closure and
linear integer arithmetic. -/
syntax "tlac_inductive" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| tlac_inductive [$ids,*]) => `(tactic| (
      simp only [$[$(ids.getElems):ident],*, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] at *
      grind))

/-- `deep predicate ↔ shallow predicate`. -/
syntax "tlac_pred" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| tlac_pred [$ids,*]) => `(tactic| (
      simp [$[$(ids.getElems):ident],*, Expr.eval] <;> grind))

/-- `action ↔ relation of the compiled guarded assignments`. -/
syntax "tlac_link" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| tlac_link [$ids,*]) => `(tactic| (
      simp [$[$(ids.getElems):ident],*, Act.rel, Agree, Act.next, applyUpds, St.set, Expr.eval,
        Prog.slots] <;> grind))

end Tlac
