module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-! # Summing the ZX optimization reward

Nägele and Marquardt, arXiv:2311.18588v3, §3. The immediate reward
is the reduction in node count across a chosen local action.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RlZx24

open scoped BigOperators

/-- On a finite trajectory the sum of undiscounted changes in node
count is exactly the reduction from the initial to the final diagram. -/
theorem node_reward_telescopes (size : ℕ → ℕ) (steps : ℕ) :
    (∑ i ∈ Finset.range steps, ((size i : ℤ) - size (i + 1))) =
      (size 0 : ℤ) - size steps := by
  induction steps with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      omega

/-- For trajectories of the same initial size, a larger undiscounted
return is equivalent to a smaller final size. -/
theorem reward_order_iff {first second : ℕ → ℕ} {m n : ℕ}
    (sameStart : first 0 = second 0) :
    (∑ i ∈ Finset.range m, ((first i : ℤ) - first (i + 1))) ≤
      (∑ i ∈ Finset.range n, ((second i : ℤ) - second (i + 1))) ↔ second n ≤ first m := by
  rw [node_reward_telescopes, node_reward_telescopes, sameStart]
  omega

/-- The discounted return is determined by the initial and final
sizes and a geometric sum over the intervening sizes. -/
theorem discounted_reward_eq {R : Type*} [CommRing R] (size : ℕ → R)
    (discount : R) (steps : ℕ) :
    (∑ i ∈ Finset.range steps, discount ^ i * (size i - size (i + 1))) =
      size 0 - discount ^ steps * size steps -
        (1 - discount) * (∑ i ∈ Finset.range steps, discount ^ i * size (i + 1)) := by
  induction steps with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
      ring

end QatlibQuantumCircuits.RlZx24
