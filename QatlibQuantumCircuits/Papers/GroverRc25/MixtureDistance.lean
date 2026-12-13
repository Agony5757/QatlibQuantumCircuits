module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Total variation for randomized compilations of a fixed circuit

Ishii and collaborators, arXiv:2503.05344v4, §§2.1–2.2, total variation distance.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.GroverRc25

/-- Half the sum of absolute coordinate differences of two outcome vectors. -/
noncomputable def variation {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

/-- Averaging randomized output distributions cannot increase their average
total variation from a common ideal output. -/
theorem mixture_variation_le {X S : Type*} [Fintype X] [Fintype S]
    (w : S → ℝ) (p : S → X → ℝ) (q : X → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hnorm : ∑ s, w s = 1) :
    variation (fun x => ∑ s, w s * p s x) q ≤ ∑ s, w s * variation (p s) q := by
  unfold variation
  have h (x : X) : |(∑ s, w s * p s x) - q x| ≤ ∑ s, w s * |p s x - q x| := by
    rw [show (∑ s, w s * p s x) - q x = ∑ s, w s * (p s x - q x) by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul]]
    simpa only [abs_mul, abs_of_nonneg (hw _)] using
      (Finset.abs_sum_le_sum_abs (fun s => w s * (p s x - q x)) Finset.univ)
  calc
    _ ≤ (∑ x, ∑ s, w s * |p s x - q x|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by norm_num)
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum, mul_div_assoc]

end QatlibQuantumCircuits.GroverRc25
