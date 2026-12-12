module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! # The phase-tolerant QFAST objective

The QFAST paper arXiv:2103.07093v1, §4.4, replaces the real trace overlap
by its absolute value. That value is the maximum attainable real overlap
when the global phase may vary.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Qfast21

/-- An arbitrary unit-modulus phase cannot make the real overlap exceed the
absolute overlap. -/
theorem real_overlap_le (overlap phase : ℂ) (unit : ‖phase‖ = 1) :
    (overlap * phase).re ≤ ‖overlap‖ := by
  calc
    _ ≤ ‖overlap * phase‖ := Complex.re_le_norm _
    _ = _ := by rw [Complex.norm_mul, unit, mul_one]

/-- A unit-modulus phase can attain the absolute overlap, including the
zero-overlap case. -/
theorem exists_aligning_phase (overlap : ℂ) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ (overlap * phase).re = ‖overlap‖ := by
  by_cases zero : overlap = 0
  · exact ⟨1, norm_one, by simp [zero]⟩
  have hnorm : ‖overlap‖ ≠ 0 := norm_ne_zero_iff.mpr zero
  have positive : 0 < ‖overlap‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
  refine ⟨(star overlap) / (‖overlap‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg positive.le, div_self hnorm]
  · rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re, pow_two,
      mul_div_cancel_right₀ _ hnorm]

end QatlibQuantumCircuits.Qfast21
