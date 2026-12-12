module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

/-! # Independent averaging of dressed gate cycles

Winick, Wallman, Dahlen, Hincks, Ospadov and Emerson, arXiv:2212.07500v1,
Theorem 1 and the independent twirl average.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NoiseSupp22

open scoped BigOperators

/-- The uniform average of a finite matrix family. -/
noncomputable def average {I X Y : Type*} [Fintype I] (F : I → Matrix X Y ℂ) :
    Matrix X Y ℂ :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, F i

/-- Averaging over two independent finite choices gives the product of the separate
averages, allowing a shared finite intermediate basis. -/
theorem average_independent_cycles {I J X Y Z : Type*} [Fintype I] [Fintype J] [Fintype Y]
    (A : I → Matrix Y X ℂ) (B : J → Matrix Z Y ℂ) :
    average (fun ij : I × J => B ij.2 * A ij.1) = average B * average A := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  rw [← Finset.smul_sum, smul_smul, mul_comm ((Fintype.card I : ℂ)⁻¹), Finset.sum_comm]

end QatlibQuantumCircuits.NoiseSupp22
