module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # Comparing combinations of circuit resource metrics

Fischbach, Talbot and Bouvry, arXiv:2509.20663v6, §7, target metrics.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxReview26

open scoped BigOperators

/-- A nonnegative linear weighting respects improvement in every selected resource metric. -/
theorem weighted_cost_monotone {I : Type*} [Fintype I] (weight old new : I → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (h : ∀ i, new i ≤ old i) :
    (∑ i, weight i * new i) ≤ ∑ i, weight i * old i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-- Strict improvement in a positively weighted metric gives a strictly lower score
when all other metrics also weakly improve. -/
theorem weighted_cost_strict {I : Type*} [Fintype I] (weight old new : I → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (h : ∀ i, new i ≤ old i) (i : I)
    (positive : 0 < weight i) (better : new i < old i) :
    (∑ j, weight j * new j) < ∑ j, weight j * old j := by
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left better positive⟩

end QatlibQuantumCircuits.ZxReview26
