module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Discarding the control after coherent controlled evolution

Burgholzer and Wille, arXiv:2106.01099v2, §4 and Figure 3, deferred measurements.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NonUnitary21

open scoped Matrix BigOperators

/-- A coherent controlled map as a block-diagonal finite matrix. -/
def controlled {C X : Type*} [DecidableEq C] (U : C → Matrix X X ℂ) :
    Matrix (C × X) (C × X) ℂ :=
  fun a b => if a.1 = b.1 then U a.1 a.2 b.2 else 0

/-- The density-matrix block with equal control input and output. -/
def branch {C X : Type*} (ρ : Matrix (C × X) (C × X) ℂ) (c : C) : Matrix X X ℂ :=
  fun i j => ρ (c, i) (c, j)

/-- Discarding the control is the sum of its diagonal blocks. -/
def discardControl {C X : Type*} [Fintype C] (ρ : Matrix (C × X) (C × X) ℂ) :
    Matrix X X ℂ :=
  ∑ c, branch ρ c

/-- Evolving coherently and then discarding the control equals summing the branches of
the measured classical control. -/
theorem deferred_control_eq_branches {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]
    (U : C → Matrix X X ℂ) (ρ : Matrix (C × X) (C × X) ℂ) :
    discardControl (controlled U * ρ * (controlled U)ᴴ) = ∑ c, U c * branch ρ c * (U c)ᴴ := by
  ext i j
  simp [discardControl, Matrix.sum_apply, branch, controlled, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, apply_ite, ite_mul]

end QatlibQuantumCircuits.NonUnitary21
