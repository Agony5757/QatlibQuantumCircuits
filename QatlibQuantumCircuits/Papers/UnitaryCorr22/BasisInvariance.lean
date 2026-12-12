module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Sub-unitarity under orthogonal basis changes

Girling, Cirstoiu and Jennings, arXiv:2104.04352v3, Eqs. (24)–(26).
-/

@[expose] public section

namespace QatlibQuantumCircuits.UnitaryCorr22

open scoped Matrix

/-- The squared block norm in the sub-unitarity is invariant under independent
orthogonal changes on its input and output bases. -/
theorem block_trace_orthogonal {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : Matrix Y X ℝ) (L : Matrix Y Y ℝ) (R : Matrix X X ℝ)
    (leftOrthogonal : Lᵀ * L = 1) (rightOrthogonal : Rᵀ * R = 1) :
    ((L * T * Rᵀ)ᵀ * (L * T * Rᵀ)).trace = (Tᵀ * T).trace := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᵀ L, leftOrthogonal, Matrix.one_mul]
  rw [Matrix.trace_mul_comm R, Matrix.mul_assoc Tᵀ, Matrix.mul_assoc T,
    rightOrthogonal, Matrix.mul_one]

end QatlibQuantumCircuits.UnitaryCorr22
