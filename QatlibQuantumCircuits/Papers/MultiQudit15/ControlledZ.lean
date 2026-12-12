module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic

/-! # Generalized controlled-Z on a pair of qudits

Di and Wei, arXiv:1506.04394v1, §III.B and Figure 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MultiQudit15

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- A generalized controlled-Z applies a minus sign exactly on the selected pair of labels. -/
def controlledZ (i : I) (j : J) : Matrix (I × J) (I × J) ℂ :=
  Matrix.diagonal fun label => if label = (i, j) then -1 else 1

/-- Exchanging the control and target registers exchanges the selected labels and preserves
the generalized controlled-Z matrix under the corresponding basis permutation. -/
theorem controlledZ_swap (i : I) (j : J) :
    (controlledZ i j).submatrix (Equiv.prodComm J I) (Equiv.prodComm J I) = controlledZ j i := by
  ext a b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  simp [controlledZ, Matrix.diagonal_apply, and_comm]

/-- Conjugation by the sign in the selected two-dimensional target subspace reverses
the sine entries of a real rotation, the local identity used to optimize controlled rotations. -/
theorem rotation_sign (c s : ℂ) :
    Matrix.diagonal ![1, -(1 : ℂ)] * !![c, -s; s, c] * Matrix.diagonal ![1, -(1 : ℂ)] =
      !![c, s; -s, c] := by
  ext r t
  fin_cases r <;> fin_cases t <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

end QatlibQuantumCircuits.MultiQudit15
