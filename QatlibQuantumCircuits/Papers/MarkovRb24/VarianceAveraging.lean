module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Conditional averaging and the variance of benchmark readouts

Figueroa-Romero and collaborators, arXiv:2305.04704v2, Result 2, Eqs. (10)–(11).
-/

@[expose] public section

namespace QatlibQuantumCircuits.MarkovRb24

open scoped BigOperators

/-- Replacing each conditional readout table by its mean reduces the
squared deviation from any common center. -/
theorem conditional_average_sq_le {X : Type*} [Fintype X]
    (weight value : X → ℝ) (hw : ∀ x, 0 ≤ weight x) (total : ∑ x, weight x = 1) (center : ℝ) :
    ((∑ x, weight x * value x) - center) ^ 2 ≤
      ∑ x, weight x * (value x - center) ^ 2 := by
  let mean := ((∑ x, weight x * value x) - center)
  have centered : (∑ x, weight x * (value x - center)) = mean := by
    simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
  have expand (x : X) :
      weight x * (value x - center - mean) ^ 2 =
        weight x * (value x - center) ^ 2 - 2 * mean * (weight x * (value x - center)) +
          weight x * mean ^ 2 := by ring
  have nonnegative : 0 ≤ ∑ x, weight x * (value x - center - mean) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, total, one_mul, centered] at nonnegative
  have identity : (∑ x, weight x * (value x - center) ^ 2) - 2 * mean * mean + mean ^ 2 =
      (∑ x, weight x * (value x - center) ^ 2) - mean ^ 2 := by ring
  rw [identity, sub_nonneg] at nonnegative
  exact nonnegative

/-- Averaging the conditional squares over a nonnegative gate distribution
preserves the variance comparison. -/
theorem variance_averaging_le {G X : Type*} [Fintype G] [Fintype X]
    (outer : G → ℝ) (weight value : G → X → ℝ) (hOuter : ∀ g, 0 ≤ outer g)
    (hWeight : ∀ g x, 0 ≤ weight g x) (total : ∀ g, ∑ x, weight g x = 1) (center : ℝ) :
    (∑ g, outer g * ((∑ x, weight g x * value g x) - center) ^ 2) ≤
      ∑ g, outer g * ∑ x, weight g x * (value g x - center) ^ 2 :=
  Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (conditional_average_sq_le (weight g) (value g)
      (hWeight g) (total g) center) (hOuter g)

end QatlibQuantumCircuits.MarkovRb24
