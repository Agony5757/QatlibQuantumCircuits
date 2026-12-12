module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-! # Effective polarization of independent Hamming errors

Proctor and collaborators, arXiv:2112.09853v2, Eq. (1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ScaleMirror22

open scoped BigOperators

/-- The mirror weighted Hamming moment for independent identically distributed
binary errors is the depth power of the one-bit moment. -/
theorem binomial_hamming_moment (n : ℕ) (error weight : ℝ) :
    (∑ k ∈ Finset.range (n + 1), weight ^ k * (n.choose k : ℝ) *
      error ^ k * (1 - error) ^ (n - k)) = (weight * error + (1 - error)) ^ n := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

/-- The effective polarization is zero for uniform independent output bits
on any nonempty register. -/
theorem uniform_hamming_polarization (n : ℕ) :
    ((4 : ℝ) ^ n *
      (∑ k ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ k * (n.choose k : ℝ) *
        (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k)) - 1) / ((4 : ℝ) ^ n - 1) = 0 := by
  rw [binomial_hamming_moment]
  have factor : (-1 / 2 : ℝ) * (1 / 2 : ℝ) + (1 - 1 / 2) = (4 : ℝ)⁻¹ := by norm_num
  rw [factor, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow, sub_self, zero_div]

end QatlibQuantumCircuits.ScaleMirror22
