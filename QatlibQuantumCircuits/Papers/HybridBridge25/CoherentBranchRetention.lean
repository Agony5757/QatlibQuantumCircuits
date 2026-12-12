module

public import QatlibQuantumCircuits.Papers.NonUnitary21.DeferredMeasurement

/-! # Deferred measured branches with outcome labels retained

Ricciardi, Bardin, Chareton and Valiron, arXiv:2511.22523v1,
Definition 2 and Theorem 1, the controlled operation step.
-/

@[expose] public section

namespace QatlibQuantumCircuits.HybridBridge25

open NonUnitary21
open scoped Matrix BigOperators

/-- Remove control off-diagonal entries while retaining all outcome labels. -/
def dephase {C X : Type*} [DecidableEq C] (ρ : Matrix (C × X) (C × X) ℂ) :
    Matrix (C × X) (C × X) ℂ :=
  fun a b => if a.1 = b.1 then ρ a b else 0

/-- Coherent controlled evolution can precede dephasing of the measured control without
changing the joint outcome-labelled blocks. -/
theorem controlled_dephase {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]
    (U : C → Matrix X X ℂ) (ρ : Matrix (C × X) (C × X) ℂ) :
    dephase (controlled U * ρ * (controlled U)ᴴ) = controlled U * dephase ρ * (controlled U)ᴴ := by
  ext row col
  rcases row with ⟨a, i⟩
  rcases col with ⟨b, j⟩
  by_cases h : a = b
  · subst b
    simp [dephase, controlled, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      apply_ite, ite_mul]
  · simp [dephase, controlled, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      apply_ite, ite_mul, h]

end QatlibQuantumCircuits.HybridBridge25
