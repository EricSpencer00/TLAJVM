/-! # Behaviours and invariance -/
namespace Tlac

inductive Reachable {S : Type} (Init : S → Prop) (Next : S → S → Prop) : S → Prop
  | init {s} : Init s → Reachable Init Next s
  | step {s t} : Reachable Init Next s → Next s t → Reachable Init Next t

/-- The safety part of a TLA+ specification: `Init /\ [][Next]_vars`, stuttering included.
Fairness conjuncts only remove behaviours, so every safety theorem also holds with them. -/
def Behavior {S : Type} (Init : S → Prop) (Next : S → S → Prop) (σ : Nat → S) : Prop :=
  Init (σ 0) ∧ ∀ n, Next (σ n) (σ (n + 1)) ∨ σ (n + 1) = σ n

theorem Behavior.reachable {S : Type} {Init : S → Prop} {Next : S → S → Prop} {σ : Nat → S}
    (h : Behavior Init Next σ) : ∀ n, Reachable Init Next (σ n)
  | 0 => .init h.1
  | n + 1 => by
    rcases h.2 n with hn | hn
    · exact .step (h.reachable n) hn
    · rw [hn]; exact h.reachable n

theorem Reachable.invariant {S : Type} {Init : S → Prop} {Next : S → S → Prop} {I : S → Prop}
    (h0 : ∀ s, Init s → I s) (h1 : ∀ s t, I s → Next s t → I t) {s : S}
    (h : Reachable Init Next s) : I s := by
  induction h with
  | init h => exact h0 _ h
  | step _ hn ih => exact h1 _ _ ih hn

end Tlac
