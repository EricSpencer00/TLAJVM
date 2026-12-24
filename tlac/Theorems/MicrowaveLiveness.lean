import Generated.Microwave
/-!
# `HeatLiveness` is false in `Microwave.tla`

The specification claims `radiation = ON ~> radiation = OFF` under weak fairness of `Tick`. It does not
hold, even among behaviours that satisfy the cfg's `CONSTRAINT time <= 6`: pressing `IncrementTime`
again before the timer reaches zero keeps the microwave radiating while `Tick` still happens
infinitely often. TLC reports the same counterexample. Hand-written, not generated.
-/
namespace Microwave
open Tlac

/-- `WF_vars(A)`: if `<<A>>_vars` is enabled from some point on, it is eventually taken. -/
def WeakFair (A : State → State → Prop) (σ : Nat → State) : Prop :=
  ∀ n, (∀ m, n ≤ m → ∃ t, A (σ m) t ∧ t ≠ σ m) → ∃ m, n ≤ m ∧ A (σ m) (σ (m + 1)) ∧ σ (m + 1) ≠ σ m

def LeadsTo (P Q : State → Prop) (σ : Nat → State) : Prop := ∀ n, P (σ n) → ∃ m, n ≤ m ∧ Q (σ m)

/-- Toggle power, add 3 s, start; then repeat: tick, tick, add 3 s, tick. -/
def loop : Nat → State
  | 0 => ⟨CLOSED, 0, OFF, OFF⟩
  | 1 => ⟨CLOSED, 0, OFF, ON⟩
  | 2 => ⟨CLOSED, 3, OFF, ON⟩
  | n + 3 => ⟨CLOSED, if n % 4 = 3 then 4 else 3 - ((n % 4 : Nat) : Int), ON, ON⟩

theorem loop_tick (k : Nat) : Tick (loop (4 * k + 3)) (loop (4 * k + 3 + 1)) := by
  simp [loop, Tick, show (4 * k + 1) % 4 = 1 by omega]

theorem loop_behavior : Behavior Init Next loop := by
  refine ⟨by simp [loop, Init], fun n => .inl ?_⟩
  match n with
  | 0 => simp [loop, Next, TogglePower, ON, OFF]
  | 1 => simp [loop, Next, IncrementTime]
  | 2 => simp [loop, Next, Start]
  | n + 3 =>
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h | h
    · have h' : (n + 1) % 4 = 1 := by omega
      exact .inr (.inr (.inr (.inl (by simp [loop, Tick, h, h']))))
    · have h' : (n + 1) % 4 = 2 := by omega
      exact .inr (.inr (.inr (.inl (by simp [loop, Tick, h, h']))))
    · have h' : (n + 1) % 4 = 3 := by omega
      exact .inr (.inl (by simp [loop, IncrementTime, h, h']))
    · have h' : (n + 1) % 4 = 0 := by omega
      exact .inr (.inr (.inr (.inl (by simp [loop, Tick, h, h']))))

theorem heatLiveness_fails :
    ∃ σ, Behavior Init Next σ ∧ WeakFair Tick σ ∧ (∀ n, (σ n).time ≤ 6) ∧
      ¬ LeadsTo (fun s => s.radiation = ON) (fun s => s.radiation = OFF) σ := by
  refine ⟨loop, loop_behavior, fun n _ => ⟨4 * n + 3, by omega, loop_tick n, ?_⟩, fun n => ?_, fun h => ?_⟩
  · intro h
    have h1 := (loop_tick n).1
    have h2 := (loop_tick n).2.1
    rw [h] at h2; omega
  · match n with
    | 0 | 1 | 2 => simp [loop]
    | n + 3 => simp only [loop]; split <;> omega
  · obtain ⟨m, hm, h⟩ := h 3 rfl
    match m, hm with
    | m + 3, _ => simp [loop, ON, OFF] at h

end Microwave

#eval Tlac.audit `Microwave.heatLiveness_fails
