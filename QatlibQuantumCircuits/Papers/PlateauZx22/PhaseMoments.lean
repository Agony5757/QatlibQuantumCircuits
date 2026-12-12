module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Uniform phase averages for the ZX integration rule

Zhao and Gao, arXiv:2102.01828v2, Lemma 1 and Appendix C.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PlateauZx22

/-- The positive first Fourier mode vanishes over the full symmetric phase interval. -/
theorem positive_phase_integral :
    (∫ angle in -Real.pi..Real.pi, Complex.exp ((angle : ℂ) * Complex.I)) = 0 := by
  simp [integral_exp_mul_I_eq_sin, Real.sin_pi]

/-- The negative first Fourier mode vanishes over the same interval. -/
theorem negative_phase_integral :
    (∫ angle in -Real.pi..Real.pi, Complex.exp (-((angle : ℂ) * Complex.I))) = 0 := by
  have reflected := intervalIntegral.integral_comp_neg
    (a := -Real.pi) (b := Real.pi) (fun angle : ℝ => Complex.exp ((angle : ℂ) * Complex.I))
  simpa only [Complex.ofReal_neg, neg_mul, neg_neg, positive_phase_integral] using reflected

/-- Entries of a phase paired with its conjugate, indexed by two Boolean phase branches. -/
noncomputable def phaseCoefficient (row col : Bool) (angle : ℝ) : ℂ :=
  if row = col then 1 else if row then Complex.exp ((angle : ℂ) * Complex.I)
    else Complex.exp (-((angle : ℂ) * Complex.I))

/-- Uniform integration of the paired coefficients removes each off-diagonal entry and
retains each diagonal entry after division by the interval length. -/
theorem phase_average (row col : Bool) :
    (∫ angle in -Real.pi..Real.pi, phaseCoefficient row col angle) /
      ((2 * Real.pi : ℝ) : ℂ) = if row = col then 1 else 0 := by
  cases row <;> cases col <;>
    simp [phaseCoefficient, intervalIntegral.integral_const, Complex.real_smul,
      sub_neg_eq_add, two_mul, positive_phase_integral, negative_phase_integral]

end QatlibQuantumCircuits.PlateauZx22
