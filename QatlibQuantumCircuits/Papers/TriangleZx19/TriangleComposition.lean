module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Composition of the matrix underlying the triangle node

Vilmart, arXiv:1804.03084v3, §2.1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TriangleZx19

open scoped Matrix

/-- The matrix family whose unit parameter is the source triangle. -/
def triangle {R : Type*} [Zero R] [One R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, a; 0, 1]

/-- Two triangle matrices compose by adding their off-diagonal entries. -/
theorem triangle_mul {R : Type*} [Semiring R] (a b : R) :
    triangle a * triangle b = triangle (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangle, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- A triangle with a negated off-diagonal entry is the inverse of the original triangle. -/
theorem triangle_inverse {R : Type*} [Ring R] (a : R) :
    triangle a * triangle (-a) = 1 := by
  rw [triangle_mul, add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangle]

end QatlibQuantumCircuits.TriangleZx19
