module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Duration of the four-pulse indirect-coupling schedule

Yuan et al., arXiv:1309.3837v1, §III.A, Eqs. (7)–(8).
The angle parameter enters the stated symmetric duration formula.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpinCoupling13

/-- The total duration, in normalized time units, assigned to the symmetric
four-pulse decomposition of the trilinear operation. -/
noncomputable def pulseTime (α : ℝ) : ℝ :=
  2 * (Real.arccos (1 / (Real.sin (|α| / 2) + Real.cos (|α| / 2))) +
    Real.arccos (Real.cos (|α| / 2) - Real.sin (|α| / 2)))

/-- Turning the angle around preserves the schedule duration. -/
theorem pulseTime_neg (α : ℝ) : pulseTime (-α) = pulseTime α := by
  simp [pulseTime]

/-- The four-pulse duration vanishes at the identity angle. -/
theorem pulseTime_zero : pulseTime 0 = 0 := by
  simp [pulseTime]

/-- The stated duration is always nonnegative wherever used as a time model. -/
theorem pulseTime_nonneg (α : ℝ) : 0 ≤ pulseTime α := by
  exact mul_nonneg zero_le_two (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _))

end QatlibQuantumCircuits.SpinCoupling13
