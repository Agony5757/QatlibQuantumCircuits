module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic

/-! # Exact correction of a unitary measurement branch

Valcarce, Grivet and Sangouard, arXiv:2508.21217v1, §2,
the conditionally clean ancilla model and the correction after outcome one.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DynamicAz25

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- In the branch-first factorization, the branch unitary times the
adjoint-prefixed correction gives the target unitary. -/
theorem branch_factorization (U V : Matrix I I ℂ) (unitary : U * Uᴴ = 1) :
    U * (Uᴴ * V) = V := by
  rw [← mul_assoc, unitary, one_mul]

/-- Applied after the branch in the column-vector execution convention,
the correction is the target times the branch adjoint. -/
theorem after_branch (U V : Matrix I I ℂ) (unitary : Uᴴ * U = 1) :
    (V * Uᴴ) * U = V := by
  rw [mul_assoc, unitary, mul_one]

end QatlibQuantumCircuits.DynamicAz25
