module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Qatlib.Concepts.Execution.Programs.Execution.WorkspaceCP.ProjectedUnitaryEncoding

/-! # The tensor compression identity for block-encoded operators

Camps and Van Beeumen, arXiv:2007.01417v2, Appendix A, Eq. (A1).
The product index type keeps each workspace adjacent to its system.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TensorEncode20

open scoped Matrix Kronecker
open Qatlib.Concepts.Execution.WorkspaceCP

variable {H K I J O P : Type*} [Fintype H] [Fintype K]

/-- Compressing a tensor product between product frames gives the tensor product of the
individual compressions, for rectangular frames and any two operators. -/
theorem compress_tensor (U : Matrix H H ℂ) (V : Matrix K K ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (L' : Matrix K P ℂ) (R' : Matrix K J ℂ) :
    compress (L ⊗ₖ L') (U ⊗ₖ V) (R ⊗ₖ R') =
      compress L U R ⊗ₖ compress L' V R' := by
  simp only [compress, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

end QatlibQuantumCircuits.TensorEncode20
