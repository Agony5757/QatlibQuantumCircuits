module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Closed forms for two Clifford hierarchy catalyst cost models

Mooney, Hill and Hollenberg, arXiv:2005.05581v3, Eqs. (4)–(7).
The parameter counts hierarchy levels above the T gate at level three.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CliffCost20

/-- Average T count when the two catalyst outputs are used directly. -/
noncomputable def directCost : ℕ → ℝ
  | 0 => 1
  | n + 1 => (4 + directCost n) / 2

/-- Average T count when the catalyst outputs are used as intermediate states. -/
def stateCost : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 + stateCost n

/-- The direct-use recurrence approaches four with an exact geometric correction. -/
theorem directCost_formula (n : ℕ) : directCost n = 4 - 3 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [directCost]
  | succ n ih => rw [directCost, ih, pow_succ]; ring

/-- The intermediate-state recurrence grows by exactly two for each extra level. -/
theorem stateCost_formula (n : ℕ) : stateCost n = 1 + 2 * (n : ℝ) := by
  induction n with
  | zero => simp [stateCost]
  | succ n ih => rw [stateCost, ih, Nat.cast_succ]; ring

end QatlibQuantumCircuits.CliffCost20
