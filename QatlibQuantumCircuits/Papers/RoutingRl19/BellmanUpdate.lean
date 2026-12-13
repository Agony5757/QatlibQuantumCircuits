module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! Exact scalar calculations for the affine Bellman update. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.RoutingRl19

/-- The deterministic Bellman update with the best next-state value supplied. -/
def update (alpha gamma reward next current : ℝ) : ℝ :=
  (1 - alpha) * current + alpha * (reward + gamma * next)

/-- The signed error from the stated target is exactly scaled by one minus the learning rate. -/
theorem update_error (alpha gamma reward next current : ℝ) :
    update alpha gamma reward next current - (reward + gamma * next) =
      (1 - alpha) * (current - (reward + gamma * next)) := by
  unfold update
  ring

/-- If the rate is at most one, the absolute error has the same nonnegative factor. -/
theorem update_contract (alpha gamma reward next current : ℝ) (ha : alpha ≤ 1) :
    |update alpha gamma reward next current - (reward + gamma * next)| =
      (1 - alpha) * |current - (reward + gamma * next)| := by
  rw [update_error, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha)]

end QatlibQuantumCircuits.RoutingRl19
