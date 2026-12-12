module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic

/-! # Binomial count model for fully randomized benchmarking

Kwiatkowski and collaborators, arXiv:2312.15836v2, §2, the outcome count likelihood.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FullRandom26

open scoped BigOperators

/-- The mass of the recorded count of successful independent trials. -/
noncomputable def countMass (trials : ℕ) (success : ℝ) (count : ℕ) : ℝ :=
  (trials.choose count : ℝ) * success ^ count * (1 - success) ^ (trials - count)

/-- The finite count model has unit mass. -/
theorem count_mass_normalized (trials : ℕ) (success : ℝ) :
    (∑ count ∈ Finset.range (trials + 1), countMass trials success count) = 1 := by
  calc
    _ = (success + (1 - success)) ^ trials := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro count h
      unfold countMass
      ring
    _ = 1 := by simp

/-- The count model assigns nonnegative masses when the success parameter is a probability. -/
theorem count_mass_nonnegative (trials count : ℕ) {success : ℝ} (hs : 0 ≤ success)
    (ht : success ≤ 1) : 0 ≤ countMass trials success count := by
  unfold countMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs _))
    (pow_nonneg (sub_nonneg.mpr ht) _)

end QatlibQuantumCircuits.FullRandom26
