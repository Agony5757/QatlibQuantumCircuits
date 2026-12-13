module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Simplifying the scalar summands of an adaptive theorem bound

arXiv:2010.15103v2, Eq. (2) and Proposition 2.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.AdaptiveQrom20

/-- When its argument is a nonnegative probability mass at most one,
a scalar per-round contribution is at most three halves its square root. -/
theorem sqrt_dominates (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    Real.sqrt x + x / 2 ≤ (3 / 2) * Real.sqrt x := by
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq := Real.sq_sqrt h₀
  have hu : Real.sqrt x ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h₁
  have hh := mul_nonneg hs (sub_nonneg.mpr hu)
  nlinarith

/-- The accumulated scalar expression satisfies the source's uniform
bound whenever every round lies below a common capped argument. -/
theorem aggregate_bound {I : Type*} (rounds : Finset I) (arg : I → ℝ) (cap : ℝ)
    (h₀ : ∀ i ∈ rounds, 0 ≤ arg i) (hcap : ∀ i ∈ rounds, arg i ≤ cap) (hc : cap ≤ 1) :
    (∑ i ∈ rounds, (Real.sqrt (arg i) + arg i / 2)) ≤
      (rounds.card : ℝ) * ((3 / 2) * Real.sqrt cap) := by
  calc
    _ ≤ ∑ _ ∈ rounds, (3 / 2) * Real.sqrt cap := by
      apply Finset.sum_le_sum
      intro i hi
      exact (sqrt_dominates _ (h₀ i hi) ((hcap i hi).trans hc)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcap i hi)) (by positivity))
    _ = _ := by simp [nsmul_eq_mul]

end QatlibQuantumCircuits.AdaptiveQrom20
