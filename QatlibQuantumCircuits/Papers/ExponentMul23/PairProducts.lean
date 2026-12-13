module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Exact multiplication with sums of exponent pairs

arXiv:2309.10204v3, §2.1, exponent-adder multiplication examples.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.ExponentMul23

/-- The product of two numbers given by their nonzero binary positions
is the sum of powers at all pairwise exponent sums. -/
theorem exponent_product (a b : Finset ℕ) :
    (∑ i ∈ a, (2 : ℕ) ^ i) * (∑ j ∈ b, (2 : ℕ) ^ j) =
      ∑ i ∈ a, ∑ j ∈ b, (2 : ℕ) ^ (i + j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, pow_add]

/-- A bounded exponent histogram gives the same product when all pair
sums occur below the histogram limit. -/
theorem histogram_product (a b : Finset ℕ) (limit : ℕ)
    (bounded : ∀ i ∈ a, ∀ j ∈ b, i + j < limit) :
    (∑ e ∈ Finset.range limit, ∑ i ∈ a, ∑ j ∈ b,
      if i + j = e then (2 : ℕ) ^ e else 0) =
      (∑ i ∈ a, (2 : ℕ) ^ i) * (∑ j ∈ b, (2 : ℕ) ^ j) := by
  rw [exponent_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (i + j)]
  · simp
  · intro e _ he
    simp [Ne.symm he]
  · exact fun h => (h (Finset.mem_range.mpr (bounded i hi j hj))).elim

end QatlibQuantumCircuits.ExponentMul23
