module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Two-shot random survival likelihood

Hincks and collaborators, arXiv:1802.00401v1, §4, Eqs. (7)–(9).
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.BayesianRb18

/-- The difference between two successes for a shared randomized circuit
and for independent circuits is precisely its survival variance. -/
theorem repeated_success_gap {S : Type*} [Fintype S] (w q : S → ℝ)
    (hw : ∑ s, w s = 1) :
    (∑ s, w s * q s ^ 2) - (∑ s, w s * q s) ^ 2 =
      ∑ s, w s * (q s - ∑ t, w t * q t) ^ 2 := by
  let μ := ∑ s, w s * q s
  change (∑ s, w s * q s ^ 2) - μ ^ 2 = ∑ s, w s * (q s - μ) ^ 2
  calc
    _ = (∑ s, w s * q s ^ 2) - 2 * μ * μ + μ ^ 2 := by ring
    _ = (∑ s, w s * q s ^ 2) - 2 * μ * (∑ s, w s * q s) +
        μ ^ 2 * (∑ s, w s) := by rw [hw, mul_one]
    _ = ∑ s, w s * (q s - μ) ^ 2 := by
      have hCross : 2 * μ * (∑ s, w s * q s) = ∑ s, (2 * μ) * (w s * q s) :=
        Finset.mul_sum _ _ _
      have hNorm : μ ^ 2 * (∑ s, w s) = ∑ s, μ ^ 2 * w s := Finset.mul_sum _ _ _
      rw [hCross, hNorm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- The two-shot likelihood of one success is twice the difference between
the first and second moments of the randomized circuit survival. -/
theorem one_of_two_likelihood {S : Type*} [Fintype S] (w q : S → ℝ) :
    (∑ s, w s * (2 * q s * (1 - q s))) =
      2 * ((∑ s, w s * q s) - ∑ s, w s * q s ^ 2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

end QatlibQuantumCircuits.BayesianRb18
