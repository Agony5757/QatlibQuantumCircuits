module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Scalar good-branch overlap and depth decay

arXiv:2012.05340v2, Eqs. (22)–(24).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RobustQram20

/-- When the good-branch amplitude is at least half and the bad part
has norm at most its complementary weight, the squared norm has the
paper's lower bound. -/
theorem good_branch_bound (good : ℝ) (bad : ℂ) (hg : 1 / 2 ≤ good)
    (hb : ‖bad‖ ≤ 1 - good) :
    (2 * good - 1) ^ 2 ≤ ‖(good : ℂ) + bad‖ ^ 2 := by
  have h₀ : 0 ≤ good := by linarith
  have hReverse := norm_sub_norm_le (good : ℂ) (-bad)
  rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀] at hReverse
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The per-level good-fraction factor multiplies from a clean root. -/
def expectedGood (layerFactor : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => layerFactor * expectedGood layerFactor n

/-- The recurrence gives the depth power for all finite depths. -/
theorem expected_good_power (layerFactor : ℝ) (depth : ℕ) :
    expectedGood layerFactor depth = layerFactor ^ depth := by
  induction depth with
  | zero => simp [expectedGood]
  | succ n ih => rw [expectedGood, ih, pow_succ', mul_comm]

end QatlibQuantumCircuits.RobustQram20
