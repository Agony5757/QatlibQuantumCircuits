module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Path probability formulas in a bit-flip router model

arXiv:1502.03450v4, §III A, Eqs. (5)–(8).
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.BucketNoise15

/-- Products of per-step survival reduce to the exponent for any path. -/
theorem any_path_formula (s : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range n, s ^ k) = s ^ (n * (n - 1) / 2) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

/-- Right-path survival has one additional factor for each address bit. -/
theorem right_path_factor (s : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), s ^ k) =
      (∏ k ∈ Finset.range n, s ^ k) * s ^ n :=
  Finset.prod_range_succ ..

/-- Wrong-path probability is the any-path probability times the
complement of the extra right-path survival factor. -/
theorem wrong_path_factor (s : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range n, s ^ k) - (∏ k ∈ Finset.range (n + 1), s ^ k) =
      s ^ (n * (n - 1) / 2) * (1 - s ^ n) := by
  rw [right_path_factor, any_path_formula]
  ring

end QatlibQuantumCircuits.BucketNoise15
