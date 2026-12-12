module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # Ising energy expectations after circuit sampling

Johnson, Job and Adachi, arXiv:2508.14142v2, Eq. (1) and the energy landscapes.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QaoaFrames25

open scoped BigOperators

/-- Expected Ising energy decomposes into weighted one- and two-spin moments. -/
theorem expected_ising_energy {X V E : Type*} [Fintype X] [Fintype V] [Fintype E]
    (p : X → ℝ) (spin : X → V → ℝ) (source target : E → V) (coupling : E → ℝ) (field : V → ℝ) :
    (∑ x, p x * (-(∑ e, coupling e * (spin x (source e) * spin x (target e))) -
      ∑ v, field v * spin x v)) =
    -(∑ e, coupling e * ∑ x, p x * (spin x (source e) * spin x (target e))) -
      ∑ v, field v * ∑ x, p x * spin x v := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (p _) (coupling _)]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (p _) (field _)]

/-- For a uniformly bounded energy table, variation in observed probabilities gives
an explicit bound on the change of the sampled expected energy. -/
theorem expectation_error_le {X : Type*} [Fintype X] (p q energy : X → ℝ)
    {energyBound : ℝ} (bounded : ∀ x, |energy x| ≤ energyBound) :
    |(∑ x, p x * energy x) - ∑ x, q x * energy x| ≤
      energyBound * ∑ x, |p x - q x| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [← sub_mul]
  calc
    _ ≤ ∑ x, |(p x - q x) * energy x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      rw [abs_mul, mul_comm energyBound]
      exact mul_le_mul_of_nonneg_left (bounded x) (abs_nonneg _)

end QatlibQuantumCircuits.QaoaFrames25
