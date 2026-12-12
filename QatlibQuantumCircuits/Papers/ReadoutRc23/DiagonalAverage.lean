module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Computational dephasing in the one-qubit measurement twirl

Beale and Wallman, arXiv:2304.06599v1, Lemma 1, Eqs. (35)–(36).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ReadoutRc23

open scoped Matrix

/-- The two computational-basis phases of Pauli Z. -/
def zPhase (i : Fin 2) : ℂ := if i = 0 then 1 else -1

/-- Averaging identity and Pauli-Z conjugation dephases precisely the off-diagonal terms. -/
theorem average_z_conjugation (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • (A + Matrix.diagonal zPhase * A * Matrix.diagonal zPhase) =
      Matrix.diagonal (fun i => A i i) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [zPhase] <;> ring

end QatlibQuantumCircuits.ReadoutRc23
