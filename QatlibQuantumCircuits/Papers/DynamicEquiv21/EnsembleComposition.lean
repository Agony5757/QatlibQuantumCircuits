module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Sequential functionality of finite operator ensembles

Hong, Feng, Li and Ying, arXiv:2106.01658v1, Definition 2, item 3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DynamicEquiv21

open scoped BigOperators Matrix

/-- The linear map on density matrices represented by a finite operator ensemble. -/
def ensembleMap {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    (A : I → Matrix Y X ℂ) (ρ : Matrix X X ℂ) : Matrix Y Y ℂ :=
  ∑ i, A i * ρ * (A i)ᴴ

/-- Sequencing two ensemble maps uses the products of all pairs of operators. -/
theorem ensembleMap_comp {I J X Y Z : Type*}
    [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    (A : I → Matrix Y X ℂ) (B : J → Matrix Z Y ℂ) (ρ : Matrix X X ℂ) :
    ensembleMap B (ensembleMap A ρ) = ensembleMap (fun ji : J × I => B ji.1 * A ji.2) ρ := by
  simp only [ensembleMap, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

end QatlibQuantumCircuits.DynamicEquiv21
