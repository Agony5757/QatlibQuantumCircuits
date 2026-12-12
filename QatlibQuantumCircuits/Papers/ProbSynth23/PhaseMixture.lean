module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-! # Exact quadratic cancellation in a symmetric mixture

The probabilistic synthesis study arXiv:2301.06307v2, §4.3,
bounds errors quadratically for suitable mixtures. A symmetric pair of
phase shifts exhibits the cancellation exactly at the scalar level.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ProbSynth23

/-- The complex coherence factor in the symmetric phase mixture. -/
noncomputable def meanPhase (angle : ℝ) : ℂ :=
  (Complex.exp ((angle : ℂ) * Complex.I) +
    Complex.exp ((-(angle : ℂ)) * Complex.I)) / 2

/-- The imaginary terms cancel for equal positive and negative phase shifts. -/
theorem meanPhase_eq_cos (angle : ℝ) : meanPhase angle = (Real.cos angle : ℂ) := by
  unfold meanPhase
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- The symmetric mixture's scalar error is half the squared magnitude of
the coherent single-shift error. -/
theorem mixed_phase_quadratic (angle : ℝ) :
    ‖1 - meanPhase angle‖ = ‖(1 : ℂ) - Complex.exp ((angle : ℂ) * Complex.I)‖ ^ 2 / 2 := by
  have euler : Complex.exp ((angle : ℂ) * Complex.I) =
      (Real.cos angle : ℂ) + (Real.sin angle : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [meanPhase_eq_cos, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one angle)),
    ← Complex.normSq_eq_norm_sq, euler, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq angle]

end QatlibQuantumCircuits.ProbSynth23
