module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Splitting signed synthesis coefficients

The multi-mode driving study arXiv:2502.13302v2, §III,
uses positive and negative copies of each coupling column in a linear program.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.MultiMode25

private theorem signed_parts (coefficient : ℝ) :
    max coefficient 0 - max (-coefficient) 0 = coefficient ∧
      max coefficient 0 + max (-coefficient) 0 = |coefficient| := by
  by_cases sign : 0 ≤ coefficient
  · simp [max_eq_left sign, max_eq_right (neg_nonpos.mpr sign), abs_of_nonneg sign]
  · have nonpos : coefficient ≤ 0 := le_of_lt (lt_of_not_ge sign)
    simp [max_eq_right nonpos, max_eq_left (neg_nonneg.mpr nonpos), abs_of_nonpos nonpos]

/-- The canonical nonnegative split over opposite columns preserves both the
linear target and the sum of absolute coefficient values. -/
theorem canonical_split {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (columns : ι → V) (coefficient : ι → ℝ) :
    (∑ i, ((max (coefficient i) 0) • columns i +
      (max (-coefficient i) 0) • (-columns i))) = (∑ i, coefficient i • columns i) ∧
    (∑ i, (max (coefficient i) 0 + max (-coefficient i) 0)) = ∑ i, |coefficient i| := by
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, (signed_parts (coefficient i)).1]
  · apply Finset.sum_congr rfl
    intro i _
    exact (signed_parts (coefficient i)).2

/-- No nonnegative split can have a smaller total weight than the original
sum of absolute coefficients. -/
theorem split_cost_lower {ι : Type*} [Fintype ι] (positive negative : ι → ℝ)
    (pos : ∀ i, 0 ≤ positive i) (neg : ∀ i, 0 ≤ negative i) :
    (∑ i, |positive i - negative i|) ≤ ∑ i, (positive i + negative i) := by
  apply Finset.sum_le_sum
  intro i _
  exact abs_le.mpr ⟨by linarith [pos i], by linarith [neg i]⟩

end QatlibQuantumCircuits.MultiMode25
