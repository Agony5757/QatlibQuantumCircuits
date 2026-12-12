module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Linearization of a finite subset bound

The unitary-synthesis lower-bound study arXiv:2508.13215v2, §5.2,
reorders a finite signed sum and uses the triangle inequality on every subset.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.QueryBound25

/-- Reordering the sums puts the subset selection outside the signed sample sum. -/
theorem signed_block_sum {ι κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    (entries : κ → ι → V) (sign : κ → ℝ) (indices : Finset ι) :
    (∑ k, sign k • ∑ i ∈ indices, entries k i) =
      ∑ i ∈ indices, ∑ k, sign k • entries k i := by
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

/-- The triangle bound is uniform over every subset of the available blocks. -/
theorem subset_norm_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    (blocks : ι → V) (indices : Finset ι) :
    ‖∑ i ∈ indices, blocks i‖ ≤ ∑ i, ‖blocks i‖ := by
  exact (norm_sum_le indices blocks).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => norm_nonneg _))

end QatlibQuantumCircuits.QueryBound25
