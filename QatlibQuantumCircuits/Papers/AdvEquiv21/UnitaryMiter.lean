module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # The reversible miter up to phase

Burgholzer and Wille, arXiv:2004.08420v2, §IV.A. The product of the
adjoint of one unitary and the other circuit can be checked against a
scalar identity in place of comparing both circuit matrices.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AdvEquiv21

open Matrix

/-- Multiplication by the adjoint of the reference unitary takes
equality up to a given scalar to the corresponding scalar identity,
and gives the converse as well. -/
theorem adjoint_miter_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (actual reference : Matrix Q Q ℂ)
    (rightInv : reference * referenceᴴ = 1)
    (leftInv : referenceᴴ * reference = 1) (phase : ℂ) :
    referenceᴴ * actual = phase • (1 : Matrix Q Q ℂ) ↔ actual = phase • reference := by
  constructor
  · intro h
    calc
      actual = reference * (referenceᴴ * actual) := by
        rw [← Matrix.mul_assoc, rightInv, Matrix.one_mul]
      _ = phase • reference := by rw [h, Matrix.mul_smul, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_smul, leftInv]

end QatlibQuantumCircuits.AdvEquiv21
