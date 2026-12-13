module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-! # Existence of a low-weight address

arXiv:2305.10310v2, Appendix C, Eq. (27), singleton address set.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.QramSurvey23

/-- At least one address among a finite, nonempty set has combined
query weight at most the arithmetic mean. -/
theorem address_le_average {I : Type*} (addresses : Finset I) (h : addresses.Nonempty)
    (mass : I → ℝ) :
    ∃ i ∈ addresses, mass i ≤ (∑ j ∈ addresses, mass j) / addresses.card := by
  by_contra! hAll
  have hCard : (0 : ℝ) < addresses.card := by positivity
  have hsum := Finset.sum_lt_sum_of_nonempty h fun j (hj : j ∈ addresses) => hAll j hj
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hCard.ne'] at hsum
  exact lt_irrefl _ hsum

/-- If total weight is bounded, that same budget divided by the
number of addresses bounds at least one address's weight. -/
theorem address_le_budget {I : Type*} (addresses : Finset I) (h : addresses.Nonempty)
    (mass : I → ℝ) (budget : ℝ) (hBudget : (∑ j ∈ addresses, mass j) ≤ budget) :
    ∃ i ∈ addresses, mass i ≤ budget / addresses.card := by
  obtain ⟨i, hi, hmass⟩ := address_le_average addresses h mass
  exact ⟨i, hi, hmass.trans (div_le_div_of_nonneg_right hBudget (by positivity))⟩

end QatlibQuantumCircuits.QramSurvey23
