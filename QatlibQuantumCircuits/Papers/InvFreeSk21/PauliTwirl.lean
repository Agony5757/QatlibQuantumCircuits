module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Exact Pauli twirling in the single-qubit Solovay–Kitaev construction

Bouland and Giurgica-Tiron, arXiv:2112.02040v1, Eq. (34) and §3.
Global signs do not affect conjugation by the two Pauli generators.
-/

@[expose] public section

namespace QatlibQuantumCircuits.InvFreeSk21

/-- Pauli X exchanges the two basis labels. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli Z negates the second basis label. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Summing conjugation by the four qubit Pauli representatives gives twice
the trace times the identity. -/
theorem pauli_twirl (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A + pauliX * A * pauliX + pauliZ * A * pauliZ + pauliX * pauliZ * A * pauliZ * pauliX =
      (2 * Matrix.trace A) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliX, pauliZ, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;>
    simp <;> ring

/-- A traceless perturbation is annihilated by the exact Pauli twirl. -/
theorem twirl_traceless (A : Matrix (Fin 2) (Fin 2) ℂ) (traceless : Matrix.trace A = 0) :
    A + pauliX * A * pauliX + pauliZ * A * pauliZ + pauliX * pauliZ * A * pauliZ * pauliX = 0 := by
  simp [pauli_twirl A, traceless]

end QatlibQuantumCircuits.InvFreeSk21
