module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # The two-depth variance of a mixture of benchmark rates

Fogarty and collaborators, arXiv:1502.05119v2, Eq. (2) and Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DriftRb15

open scoped BigOperators

/-- The difference from a single factor at depth two is precisely the
variance of the factor under the detuning ensemble. -/
theorem mixture_quadratic_gap {I : Type*} [Fintype I]
    (weight rate : I → ℝ) (total : ∑ i, weight i = 1) :
    (∑ i, weight i * rate i ^ 2) - (∑ i, weight i * rate i) ^ 2 =
      ∑ i, weight i * (rate i - ∑ j, weight j * rate j) ^ 2 := by
  let mean := ∑ i, weight i * rate i
  change (∑ i, weight i * rate i ^ 2) - mean ^ 2 = ∑ i, weight i * (rate i - mean) ^ 2
  have expand (i) : weight i * (rate i - mean) ^ 2 =
      weight i * rate i ^ 2 - 2 * mean * (weight i * rate i) + weight i * mean ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul]
  change (∑ i, weight i * rate i ^ 2) - mean ^ 2 =
    (∑ i, weight i * rate i ^ 2) - 2 * mean * mean + mean ^ 2
  ring

/-- A positively weighted factor differing from the effective one-step rate
prevents that rate from reproducing the depth-two ensemble. -/
theorem mixture_exceeds_single_rate {I : Type*} [Fintype I]
    (weight rate : I → ℝ) (total : ∑ i, weight i = 1) (nonnegative : ∀ i, 0 ≤ weight i)
    (sample : I) (hp : 0 < weight sample)
    (different : rate sample ≠ ∑ i, weight i * rate i) :
    (∑ i, weight i * rate i) ^ 2 < ∑ i, weight i * rate i ^ 2 := by
  rw [← sub_pos, mixture_quadratic_gap weight rate total]
  have termPos := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr different))
  exact termPos.trans_le
    (Finset.single_le_sum (f := fun i => weight i * (rate i - ∑ j, weight j * rate j) ^ 2)
      (fun i _ => mul_nonneg (nonnegative i) (sq_nonneg _)) (Finset.mem_univ sample))

end QatlibQuantumCircuits.DriftRb15
