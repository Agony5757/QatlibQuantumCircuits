module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Multiplication in the block-X family

De Vos and De Baerdemacker, arXiv:1512.07240v3, §3, Eq. (3)
and the block multiplication identity immediately following it.
-/

@[expose] public section

namespace QatlibQuantumCircuits.BlockZxz15

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The balanced block-X matrix, with the two symmetric blocks of Eq. (3). -/
noncomputable def blockX (V : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  (2 : ℂ)⁻¹ • Matrix.fromBlocks (1 + V) (1 - V) (1 - V) (1 + V)

/-- The block-X construction sends a product of constituent matrices to
the product of their block-X matrices. -/
theorem blockX_mul (A B : Matrix I I ℂ) : blockX A * blockX B = blockX (A * B) := by
  simp only [blockX, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;>
    simp [add_mul, sub_mul, mul_add, mul_sub] <;> ring

end QatlibQuantumCircuits.BlockZxz15
