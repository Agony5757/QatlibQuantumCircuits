module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-! # Difference of the two fidelity expressions

Rakyta and Zimborás, arXiv:2203.04426v2, §2, Eqs. (1)–(4).
The scalar argument represents the trace of the relative unitary.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AdaptiveComp22

/-- The Haar-average fidelity expression after expanding the Hilbert–Schmidt test. -/
noncomputable def averageFidelity (dimension : ℝ) (overlap : ℂ) : ℝ :=
  1 - dimension / (dimension + 1) + Complex.normSq overlap / (dimension * (dimension + 1))

/-- The Frobenius-based expression using the real part of the same trace. -/
noncomputable def frobeniusFidelity (dimension : ℝ) (overlap : ℂ) : ℝ :=
  1 - dimension / (dimension + 1) + overlap.re ^ 2 / (dimension * (dimension + 1))

/-- The gap between the two fidelities comes from the squared imaginary part
of the trace overlap. -/
theorem fidelity_gap (dimension : ℝ) (overlap : ℂ) :
    averageFidelity dimension overlap - frobeniusFidelity dimension overlap =
      overlap.im ^ 2 / (dimension * (dimension + 1)) := by
  unfold averageFidelity frobeniusFidelity
  rw [Complex.normSq_apply]
  simp only [add_div, pow_two]
  ring

/-- For a positive dimension, the Frobenius-based expression is bounded by
the Haar-average expression. -/
theorem frobeniusFidelity_le (dimension : ℝ) (overlap : ℂ) (positive : 0 < dimension) :
    frobeniusFidelity dimension overlap ≤ averageFidelity dimension overlap := by
  have gap := fidelity_gap dimension overlap
  rw [← sub_nonneg, gap]
  exact div_nonneg (sq_nonneg _) (mul_nonneg positive.le (add_nonneg positive.le zero_le_one))

end QatlibQuantumCircuits.AdaptiveComp22
