module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! # The endpoints of the dark state for remote excitation transfer

Heya and collaborators, arXiv:2502.15034v2, Eq. (4), Figure 3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RemoteCnot25

open scoped BigOperators

/-- The instantaneous dark state in the basis of left, waveguide and right excitations. -/
noncomputable def darkState (angle : ℝ) : Fin 3 → ℝ := ![Real.cos angle, 0, -Real.sin angle]

/-- The dark state has no intermediate component and unit total weight. -/
theorem dark_state_unit_weight (angle : ℝ) :
    darkState angle 1 = 0 ∧ (∑ i, darkState angle i ^ 2) = 1 := by
  constructor
  · rfl
  · rw [Fin.sum_univ_three]
    change Real.cos angle ^ 2 + (0 : ℝ) ^ 2 + (-Real.sin angle) ^ 2 = 1
    simp

/-- Rotating the mixing angle from zero to pi over two moves the occupied
endpoint from left to right and gives the exact final sign. -/
theorem dark_state_endpoints :
    darkState 0 = ![1, 0, 0] ∧ darkState (Real.pi / 2) = ![0, 0, -1] := by
  constructor <;> funext i <;> fin_cases i <;> simp [darkState]

end QatlibQuantumCircuits.RemoteCnot25
