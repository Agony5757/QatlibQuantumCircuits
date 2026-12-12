module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field

/-! # The normalized diagonal contraction for Jamiolkowski fidelity

Hong et al., arXiv:2103.11595v2, §III and §IV.A. The Bell overlap
reduces to the normalized trace of each relative Kraus operator.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NoisyEquiv21

open scoped BigOperators

/-- Expand the overlap with the normalized equal-index pair vector
in the computational basis. -/
noncomputable def bellOverlap {Q : Type*} [Fintype Q] [DecidableEq Q] (operator : Matrix Q Q ℂ) : ℂ :=
  ∑ i, ∑ j, if i = j then operator i j / (Fintype.card Q : ℂ) else 0

/-- The equal-index contraction of the operator is its normalized trace. -/
theorem bell_overlap_eq_trace {Q : Type*} [Fintype Q] [DecidableEq Q]
    (operator : Matrix Q Q ℂ) :
    bellOverlap operator = operator.trace / (Fintype.card Q : ℂ) := by
  unfold bellOverlap Matrix.trace
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [Ne.symm hji]

/-- The sum of squared Bell overlaps of relative Kraus operators equals
the sum of squared traces normalized by the square of the dimension. -/
theorem fidelity_eq_trace_sum {Q K : Type*} [Fintype Q] [DecidableEq Q] [Fintype K]
    (relative : K → Matrix Q Q ℂ) :
    (∑ k, Complex.normSq (bellOverlap (relative k))) =
      (∑ k, Complex.normSq (relative k).trace) / (Fintype.card Q : ℝ) ^ 2 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [bell_overlap_eq_trace, Complex.normSq_div, Complex.normSq_natCast]
  rw [pow_two]

end QatlibQuantumCircuits.NoisyEquiv21
