module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Total variation bounds for averaging randomized circuit outputs

Hashim and collaborators, arXiv:2010.00215v2, Eq. (1) and the total variation comparison.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Superconduct21

open scoped BigOperators

/-- The total variation expression for two finite distributions. -/
noncomputable def variation {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

/-- Mixing the observed distributions cannot give greater variation from the target
than the same mixture of their individual variations. -/
theorem variation_mixture_le {I X : Type*} [Fintype I] [Fintype X]
    (weight : I → ℝ) (observed : I → X → ℝ) (target : X → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (total : ∑ i, weight i = 1) :
    variation (fun x => ∑ i, weight i * observed i x) target ≤
      ∑ i, weight i * variation (observed i) target := by
  have atLabel (x : X) :
      |(∑ i, weight i * observed i x) - target x| ≤ ∑ i, weight i * |observed i x - target x| := by
    have rewrite : (∑ i, weight i * (observed i x - target x)) =
        (∑ i, weight i * observed i x) - target x := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
    rw [← rewrite]
    simpa [abs_mul, abs_of_nonneg (nonnegative _)] using
      (Finset.abs_sum_le_sum_abs (fun i => weight i * (observed i x - target x)) Finset.univ)
  unfold variation
  calc
    _ ≤ (∑ x, ∑ i, weight i * |observed i x - target x|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => atLabel x) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_div, mul_div_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

end QatlibQuantumCircuits.Superconduct21
