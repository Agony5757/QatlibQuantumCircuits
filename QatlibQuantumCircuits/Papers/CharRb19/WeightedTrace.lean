module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Field

/-! # Trace weighting of the character-benchmarking sectors

Helsen, Xue, Vandersypen and Wehner, arXiv:1806.02048v2, Eqs. (4)–(5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CharRb19

open scoped BigOperators

/-- Splitting the space by a complete finite family of projectors splits an
operator's trace into the sum of the traces of the sector compressions. -/
theorem sector_trace_sum {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (P : I → Matrix V V ℂ) (E : Matrix V V ℂ) (partition : ∑ i, P i = 1) :
    (∑ i, (P i * E).trace) = E.trace := by
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, partition, Matrix.one_mul]

/-- The trace-weighted sum of sector quality parameters recovers the full trace,
provided each sector used to define a quality has nonzero trace. -/
theorem weighted_quality_trace {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (P : I → Matrix V V ℂ) (E : Matrix V V ℂ) (partition : ∑ i, P i = 1)
    (nonzero : ∀ i, (P i).trace ≠ 0) :
    (∑ i, (P i).trace * ((P i * E).trace / (P i).trace)) = E.trace := by
  rw [← sector_trace_sum P E partition]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (nonzero i)]

end QatlibQuantumCircuits.CharRb19
