module

public import Mathlib.Data.Matrix.Basic

/-! # Row multiplication over a semiring

Wang, arXiv:1912.01003v3, §5.1, the diagonal row-multiplication
matrix in the algebraic ZX normal form.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SemiringZx20

open Matrix

/-- A diagonal matrix with one adjusted row coefficient. -/
def rowScale {I R : Type*} [DecidableEq I] [Zero R] [One R]
    (row : I) (coefficient : R) : Matrix I I R :=
  Matrix.diagonal fun i => if i = row then coefficient else 1

/-- This diagonal operation scales exactly one row of the matrix
and preserves the other rows. -/
theorem row_scale_apply {I J R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (row : I) (coefficient : R) (matrix : Matrix I J R) (i : I) (j : J) :
    (rowScale row coefficient * matrix) i j =
      if i = row then coefficient * matrix i j else matrix i j := by
  rw [rowScale, Matrix.diagonal_mul]
  by_cases same : i = row <;> simp [same]

/-- Two scalings on the same row multiply the two coefficients. -/
theorem row_scale_mul {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (row : I) (first second : R) :
    rowScale row first * rowScale row second = rowScale row (first * second) := by
  simp only [rowScale, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases same : i = row <;> simp [same]

end QatlibQuantumCircuits.SemiringZx20
