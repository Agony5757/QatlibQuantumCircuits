module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # The three modes of a partial two-qubit iteration

Dubovitskii and Makhlin, arXiv:2111.04192v2, Eqs. (23)–(24).
-/

@[expose] public section

namespace QatlibQuantumCircuits.PartialRb22

open scoped Matrix

/-- The error-free local twirl iteration matrix on three sector parameters. -/
noncomputable def iteration (m₁ m₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![m₁, m₂, 1 - m₁ - m₂;
     m₂, m₁, 1 - m₁ - m₂;
     (1 - m₁ - m₂) / 3, (1 - m₁ - m₂) / 3, (1 + 2 * m₁ + 2 * m₂) / 3]

/-- The common uniform parameter vector is fixed. -/
theorem uniform_mode (m₁ m₂ : ℝ) :
    iteration m₁ m₂ *ᵥ ![1, 1, 1] = ![1, 1, 1] := by
  ext i
  fin_cases i <;> norm_num [iteration, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The antisymmetric parameter vector has exactly the difference eigenvalue. -/
theorem antisymmetric_mode (m₁ m₂ : ℝ) :
    iteration m₁ m₂ *ᵥ ![1, -1, 0] = (m₁ - m₂) • (![1, -1, 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [iteration, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The other traceless parameter vector has the symmetric eigenvalue. -/
theorem symmetric_mode (m₁ m₂ : ℝ) :
    iteration m₁ m₂ *ᵥ ![3, 3, -2] =
      ((5 * m₁ + 5 * m₂ - 2) / 3) • (![3, 3, -2] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> norm_num [iteration, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end QatlibQuantumCircuits.PartialRb22
