module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! # Paired T gates and the Pauli-X conjugate

Harper and Flammia, arXiv:1608.02943v2, §I, Eq. (3) and §II.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TRb16

open scoped Matrix

/-- A single-qubit phase acting on the one-state. -/
def phaseMatrix (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, ω]

/-- If the T phase squares to i, the matrix square is the S phase gate. -/
theorem t_square_s {ω : ℂ} (square : ω ^ 2 = Complex.I) :
    phaseMatrix ω ^ 2 = phaseMatrix Complex.I := by
  rw [phaseMatrix, Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMatrix, square]

/-- Conjugating Pauli X by the T phase gives S times X,
with the precise global phase given by conjugation of the T phase. -/
theorem conjugate_pauli_x {ω : ℂ} (square : ω ^ 2 = Complex.I)
    (unit : star ω * ω = 1) :
    phaseMatrix ω * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (phaseMatrix ω)ᴴ =
      star ω • (phaseMatrix Complex.I * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have product : (starRingEnd ℂ) ω * Complex.I = ω := by
    change star ω * Complex.I = ω
    rw [← square, pow_two, ← mul_assoc, unit, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, product]

end QatlibQuantumCircuits.TRb16
