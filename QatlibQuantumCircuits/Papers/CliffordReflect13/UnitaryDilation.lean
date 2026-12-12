module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic

/-! # The self-adjoint dilation in reflection-based Clifford+T synthesis

Kliuchnikov, arXiv:1306.3200v1, Lemma 1, the auxiliary qubit dilation.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CliffordReflect13

open scoped Matrix

variable {I : Type*}

/-- The off-diagonal dilation places the gate and its adjoint in opposite ancilla blocks. -/
def dilation (U : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 0 U Uᴴ 0

/-- The dilation is self-adjoint, for any complex square matrix. -/
theorem dilation_adjoint (U : Matrix I I ℂ) : (dilation U)ᴴ = dilation U := by
  simp [dilation, Matrix.fromBlocks_conjTranspose]

/-- When the two adjoint products of the gate are identities, the auxiliary
dilation squares to the identity on the joined signal and ancilla space. -/
theorem dilation_sq [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (right : U * Uᴴ = 1) (left : Uᴴ * U = 1) :
    dilation U * dilation U = 1 := by
  simp [dilation, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, right, left]

end QatlibQuantumCircuits.CliffordReflect13
