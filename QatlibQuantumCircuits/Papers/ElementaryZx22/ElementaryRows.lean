module

public import Mathlib.Data.Matrix.Basis

/-! # Semantics of elementary row addition

Wang, arXiv:2007.13739v3, §5.1, Eqs. (22)–(23).
Left multiplication by an elementary matrix adds a scalar multiple
of one row to another.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ElementaryZx22

open Matrix

/-- Elementary row addition matrix before it acts on a vector or matrix. -/
def rowAdd {I R : Type*} [DecidableEq I] [Semiring R] (target source : I) (scalar : R) :
    Matrix I I R :=
  1 + Matrix.single target source scalar

/-- Left multiplication by the elementary matrix changes exactly the
target row, adding the scalar multiple of the source row. -/
theorem row_add_apply {I J R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (target source : I) (scalar : R) (matrix : Matrix I J R) (i : I) (j : J) :
    (rowAdd target source scalar * matrix) i j =
      if i = target then matrix i j + scalar * matrix source j else matrix i j := by
  rw [rowAdd, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  by_cases same : i = target
  · subst i
    simp only [Matrix.single_mul_apply_same, ite_true]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ same, add_zero, ite_eq_right same]

/-- Adding a multiple of a distinct source row is reversed by adding
the opposite multiple. -/
theorem inverse_row_add {I J R : Type*} [Fintype I] [DecidableEq I] [Ring R]
    (target source : I) (different : target ≠ source) (scalar : R) (matrix : Matrix I J R) :
    rowAdd target source (-scalar) * (rowAdd target source scalar * matrix) = matrix := by
  ext i j
  rw [row_add_apply, row_add_apply, row_add_apply]
  by_cases same : i = target <;> simp [same, Ne.symm different]

end QatlibQuantumCircuits.ElementaryZx22
