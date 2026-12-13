module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The finite memory bond in a purified process tensor

Zhang and collaborators, arXiv:2312.06062v1, Supplemental Material §S.III, Eq. (S3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ProcessRb23

/-- A cut resolved through a memory basis has rank at most the size of
the finite memory index. -/
theorem memory_bond_rank {L M R : Type*} [Fintype L] [Fintype M] [Fintype R]
    (left : Matrix L M ℂ) (right : Matrix M R ℂ) :
    (left * right).rank ≤ Fintype.card M :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Matching invertible changes of basis on the two sides of the memory bond
leave its contracted observable tensor exactly equal. -/
theorem memory_bond_basis_change {L M R : Type*} [Fintype M] [DecidableEq M]
    (left : Matrix L M ℂ) (right : Matrix M R ℂ)
    (changeBasis inverseBasis : Matrix M M ℂ) (h : changeBasis * inverseBasis = 1) :
    (left * changeBasis) * (inverseBasis * right) = left * right := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc changeBasis, h, Matrix.one_mul]

end QatlibQuantumCircuits.ProcessRb23
