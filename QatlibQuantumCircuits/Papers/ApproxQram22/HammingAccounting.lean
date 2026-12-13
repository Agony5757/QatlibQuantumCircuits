module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Word errors and total Hamming discrepancy

arXiv:2210.14804v2, prediction metrics in the experimental methodology.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.ApproxQram22

/-- Zero Hamming discrepancy agrees with exact word correctness. -/
theorem hamming_accepts_iff {I : Type*} [Fintype I] (pred actual : I → Bool) :
    hammingDist pred actual = 0 ↔ pred = actual :=
  hammingDist_eq_zero

/-- Every incorrectly predicted word contributes at least one bit
error. This bounds the number of failures by the total Hamming loss. -/
theorem incorrect_count_le {S I : Type*} [Fintype S] [Fintype I]
    (pred actual : S → I → Bool) :
    (∑ s, if hammingDist (pred s) (actual s) = 0 then 0 else 1) ≤
      ∑ s, hammingDist (pred s) (actual s) := by
  apply Finset.sum_le_sum
  intro s _
  by_cases h : hammingDist (pred s) (actual s) = 0
  · simp [h]
  · rw [ite_eq_right h]
    exact Nat.pos_of_ne_zero h

end QatlibQuantumCircuits.ApproxQram22
