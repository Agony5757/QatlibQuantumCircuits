module

public import Mathlib.Data.Matrix.Mul

/-! # Exact row switches for the algebraic ZX interpretation

Wang and Yeung, arXiv:2110.06898v4, Theorem 3.7.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AlgebraicZx23

/-- Interchange two output rows, leaving all other rows and column indices fixed. -/
def switchRows {R X Y : Type*} [DecidableEq X] (a b : X) (A : Matrix X Y R) : Matrix X Y R :=
  A.submatrix (Equiv.swap a b) id

/-- Repeating the same row switch restores any rectangular matrix. -/
theorem switch_rows_twice {R X Y : Type*} [DecidableEq X] (a b : X) (A : Matrix X Y R) :
    switchRows a b (switchRows a b A) = A := by
  ext i j
  simp [switchRows]

/-- Switching output rows commutes with right multiplication. -/
theorem switch_rows_mul {R X Y Z : Type*} [Semiring R] [DecidableEq X] [Fintype Y]
    (a b : X) (A : Matrix X Y R) (B : Matrix Y Z R) :
    switchRows a b (A * B) = switchRows a b A * B := by
  ext i j
  simp [switchRows, Matrix.mul_apply]

end QatlibQuantumCircuits.AlgebraicZx23
