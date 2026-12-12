module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Ring

/-! # The two-step Pauli sign average for correlated dephasing

Qi and Ng, arXiv:2010.11498v1, Table I and Eqs. (19)–(24).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CorrDephase20

/-- The four terms at two Pauli-sampled steps form two pairs according to the
sign of the product of the two nonzero Pauli labels. -/
noncomputable def twoStepPauli (localTerm nextTerm : ℝ) : ℝ :=
  (Real.exp (-(2 * localTerm + 2 * nextTerm)) +
    Real.exp (-(2 * localTerm - 2 * nextTerm)) +
      Real.exp (-(2 * localTerm - 2 * nextTerm)) +
        Real.exp (-(2 * localTerm + 2 * nextTerm))) / 4

/-- The two-step Pauli decay equals the uncorrelated factor times a hyperbolic
cosine of twice the next-step decoherence coefficient. -/
theorem two_step_pauli_cosh (localTerm nextTerm : ℝ) :
    twoStepPauli localTerm nextTerm = Real.exp (-2 * localTerm) * Real.cosh (2 * nextTerm) := by
  have sumPhase : -(2 * localTerm + 2 * nextTerm) = -2 * localTerm + -(2 * nextTerm) := by ring
  have diffPhase : -(2 * localTerm - 2 * nextTerm) = -2 * localTerm + 2 * nextTerm := by ring
  rw [twoStepPauli, sumPhase, diffPhase, Real.exp_add, Real.exp_add, Real.cosh_eq]
  ring

/-- Correlation cannot decrease this two-step decay parameter below the
time-local value at the same one-step coefficient. -/
theorem uncorrelated_two_step_le (localTerm nextTerm : ℝ) :
    Real.exp (-2 * localTerm) ≤ twoStepPauli localTerm nextTerm := by
  rw [two_step_pauli_cosh]
  conv_lhs => rw [← mul_one (Real.exp (-2 * localTerm))]
  exact mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (Real.exp_nonneg _)

end QatlibQuantumCircuits.CorrDephase20
