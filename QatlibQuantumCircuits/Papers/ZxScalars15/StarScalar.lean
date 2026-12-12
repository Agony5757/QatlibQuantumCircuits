module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.NormNum

/-! # The closed scalar spider and its inverse

Backens, arXiv:1507.03854v2, Definition 2, Lemma 3 and Eq. (11).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxScalars15

/-- The scalar interpretation of a closed green spider. -/
noncomputable def closedSpider (angle : ℝ) : ℂ :=
  1 + Complex.exp ((angle : ℂ) * Complex.I)

/-- The interpretation of the star node. -/
noncomputable def starScalar : ℂ := (2 : ℂ)⁻¹

/-- The star node cancels the closed zero-phase spider exactly. -/
theorem star_cancels_closed_spider : starScalar * closedSpider 0 = 1 := by
  norm_num [starScalar, closedSpider, Complex.exp_zero]

/-- Equal numbers of cancellation pairs still give the scalar identity. -/
theorem cancel_scalar_powers (n : ℕ) : starScalar ^ n * closedSpider 0 ^ n = 1 := by
  rw [← mul_pow, star_cancels_closed_spider, one_pow]

end QatlibQuantumCircuits.ZxScalars15
