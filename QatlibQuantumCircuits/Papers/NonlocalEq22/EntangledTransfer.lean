module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Transpose transfer across the maximally entangled ket

Sun and Wei, arXiv:2105.02634v2, Theorem 1 and the correlator calculation before it.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NonlocalEq22

open scoped Matrix Kronecker

/-- Operators on both halves of the unnormalized maximally entangled ket transfer to a
matrix product with a transpose. A common normalization scalar can be applied to both sides. -/
theorem act_on_entangled_ket {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℂ) :
    (B ⊗ₖ A) *ᵥ Matrix.vec (1 : Matrix V V ℂ) = Matrix.vec (A * Bᵀ) := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.mul_one]

/-- A conjugate pair of local matrices preserves the ket when the first matrix has a right
inverse given by its adjoint. -/
theorem conjugate_action_fixes_ket {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℂ) (hU : U * Uᴴ = 1) :
    (U.map (starRingEnd ℂ) ⊗ₖ U) *ᵥ Matrix.vec (1 : Matrix V V ℂ) =
      Matrix.vec (1 : Matrix V V ℂ) := by
  rw [act_on_entangled_ket]
  exact congrArg Matrix.vec hU

/-- The entangled ket is fixed exactly when the transferred matrix product is the identity. -/
theorem entangled_ket_fixed_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℂ) :
    (B ⊗ₖ A) *ᵥ Matrix.vec (1 : Matrix V V ℂ) = Matrix.vec (1 : Matrix V V ℂ) ↔
      A * Bᵀ = 1 := by
  rw [act_on_entangled_ket]
  exact Matrix.vec_inj

end QatlibQuantumCircuits.NonlocalEq22
