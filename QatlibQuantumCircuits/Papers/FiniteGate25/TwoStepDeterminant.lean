module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # The two-step finite-gate covariance determinant

Brillant and collaborators, arXiv:2501.06172v3, Eqs. (16)–(18).
-/

@[expose] public section

namespace QatlibQuantumCircuits.FiniteGate25

open scoped Matrix

/-- The local and neighboring coefficients of the two-gate filter matrix. -/
noncomputable def filterBlock (localTerm adjacent : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![localTerm, adjacent / 2; adjacent / 2, localTerm]

/-- For two gates with diagonal covariance, the finite determinant entering
the survival model has the explicit local and neighboring contributions. -/
theorem diagonal_covariance_determinant (s t localTerm adjacent : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (8 : ℝ) • (Matrix.diagonal ![s, t] * filterBlock localTerm adjacent)).det =
      (1 + 8 * s * localTerm) * (1 + 8 * t * localTerm) - 16 * s * t * adjacent ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.smul_apply, Matrix.diagonal_mul, filterBlock]
  ring

end QatlibQuantumCircuits.FiniteGate25
