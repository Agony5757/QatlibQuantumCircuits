module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # The fixed-length X-Z-X conjugation identity

Mehrani and collaborators, arXiv:2405.05215v1, §III and Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FixedLength24

open scoped Matrix

/-- The numerator of the positive X quarter turn after removing its square-root scale. -/
def quarterX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -Complex.I; -Complex.I, 1]

/-- The numerator of its inverse quarter turn. -/
def inverseQuarterX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, Complex.I; Complex.I, 1]

/-- Conjugating the diagonal Z rotation by the fixed quarter turns
produces the Y rotation matrix with the normalization factor cleared. -/
theorem quarter_conjugation (c s : ℂ) :
    inverseQuarterX * Matrix.diagonal ![c - Complex.I * s, c + Complex.I * s] * quarterX =
      (2 : ℂ) • (!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inverseQuarterX, quarterX, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
    ring_nf <;> simp <;> ring

end QatlibQuantumCircuits.FixedLength24
