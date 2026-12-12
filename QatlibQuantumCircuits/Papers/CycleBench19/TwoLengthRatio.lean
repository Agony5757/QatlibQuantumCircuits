module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # The cycle-benchmark ratio for two sequence lengths

Erhard and collaborators, arXiv:1902.08543v1, Eq. (27) and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CycleBench19

open scoped BigOperators

/-- A ratio between two exact length signals cancels the common prefix and
common preparation-and-measurement factor, leaving only the additional cycles. -/
theorem survival_two_length_ratio (factor : ℕ → ℝ) (scale : ℝ) (short extra : ℕ)
    (denominator : scale * (∏ j ∈ Finset.range short, factor j) ≠ 0) :
    (scale * (∏ j ∈ Finset.range (short + extra), factor j)) /
      (scale * (∏ j ∈ Finset.range short, factor j)) =
      ∏ j ∈ Finset.range extra, factor (short + j) := by
  rw [Finset.prod_range_add, ← mul_assoc, mul_div_cancel_left₀ _ denominator]

/-- For constant per-cycle fidelity the ratio is the additional-depth power. -/
theorem constant_cycle_ratio (factor scale : ℝ) (short extra : ℕ)
    (denominator : scale * factor ^ short ≠ 0) :
    (scale * factor ^ (short + extra)) / (scale * factor ^ short) = factor ^ extra := by
  rw [pow_add, ← mul_assoc, mul_div_cancel_left₀ _ denominator]

end QatlibQuantumCircuits.CycleBench19
