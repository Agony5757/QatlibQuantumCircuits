module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Reuse series and the normalized geometric stopping model

arXiv:1809.04814v2, Eq. (15).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QmlReuse18

/-- The weighted geometric series printed in the reuse analysis. -/
theorem series_value (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    (∑' n : ℕ, (n : ℝ) * r ^ n) = r / (1 - r) ^ 2 := by
  apply tsum_coe_mul_geometric_of_norm_lt_one
  simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁

/-- If each continued successful reuse has probability r independently,
the normalized stopping-time mean has one power of the denominator. -/
theorem stopping_mean (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    (∑' n : ℕ, (1 - r) * ((n : ℝ) * r ^ n)) = r / (1 - r) := by
  rw [tsum_mul_left, series_value r h₀ h₁]
  have h : 1 - r ≠ 0 := by linarith
  field_simp [h]

end QatlibQuantumCircuits.QmlReuse18
