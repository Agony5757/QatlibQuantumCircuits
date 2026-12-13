module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Probability mass of complementary flag measurements

arXiv:1901.02362v1, postselected data writing and Eq. (9).
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.CircuitDb19

/-- Success weight of the rotated flag on each orthogonal data label. -/
noncomputable def successMass {I : Type*} [Fintype I] (weight angle : I → ℝ) : ℝ :=
  ∑ i, weight i * Real.sin (angle i) ^ 2

/-- Failure weight of the other measured flag branch. -/
noncomputable def failureMass {I : Type*} [Fintype I] (weight angle : I → ℝ) : ℝ :=
  ∑ i, weight i * Real.cos (angle i) ^ 2

/-- The two postselection branches partition the original probability mass. -/
theorem branch_mass_sum {I : Type*} [Fintype I] (weight angle : I → ℝ) :
    successMass weight angle + failureMass weight angle = ∑ i, weight i := by
  unfold successMass failureMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]

/-- A normalized nonnegative set of weights gives success probability
at most one for all rotation angles. -/
theorem success_le_one {I : Type*} [Fintype I] (weight angle : I → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hn : ∑ i, weight i = 1) :
    successMass weight angle ≤ 1 := by
  have hfail : 0 ≤ failureMass weight angle := by
    unfold failureMass
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  rw [← hn, ← branch_mass_sum weight angle]
  exact le_add_of_nonneg_right hfail

end QatlibQuantumCircuits.CircuitDb19
