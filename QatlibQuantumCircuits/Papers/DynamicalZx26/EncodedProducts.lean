module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Matrix composition inside a subsystem encoding

Frei, Zakaib-Bernier, Mann, Vasmer and Albert, arXiv:2606.02542v1, Appendix C,
Eqs. (C1) and (C3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.DynamicalZx26

open scoped Matrix

/-- Encode an operator into a larger physical basis, as in the subsystem formula. -/
def encoded {L P : Type*} [Fintype L] (U : Matrix P L ℂ) (A : Matrix L L ℂ) : Matrix P P ℂ :=
  U * A * Uᴴ

/-- Products of induced operators agree with the induced product. -/
theorem encoded_mul {L P : Type*} [Fintype L] [DecidableEq L] [Fintype P]
    (U : Matrix P L ℂ) (h : Uᴴ * U = 1) (A B : Matrix L L ℂ) :
    encoded U A * encoded U B = encoded U (A * B) := by
  simp only [encoded, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, h, Matrix.one_mul]

/-- The identity is represented by an idempotent projector onto the encoded subspace. -/
theorem encoded_identity_idempotent {L P : Type*} [Fintype L] [DecidableEq L] [Fintype P]
    (U : Matrix P L ℂ) (h : Uᴴ * U = 1) :
    encoded U 1 * encoded U 1 = encoded U 1 := by
  rw [encoded_mul U h, one_mul]

end QatlibQuantumCircuits.DynamicalZx26
