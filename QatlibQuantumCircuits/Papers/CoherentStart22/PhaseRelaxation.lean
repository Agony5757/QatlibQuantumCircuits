module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Controlled-phase relaxation

Nemkov, Kiktenko, Luchnikov and Fedorov, arXiv:2205.01121v3, Figures 1–2 and §2.2.
The two-qubit computational basis is ordered 00, 01, 10, 11.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CoherentStart22

/-- The variable controlled phase of the variational architecture. -/
noncomputable def controlledPhase (angle : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun basis => if basis = 3 then Complex.exp (((Real.pi : ℂ) * angle) * Complex.I) else 1

/-- Controlled phases add their angles under sequential composition. -/
theorem controlledPhase_add (first second : ℝ) :
    controlledPhase (first + second) = controlledPhase first * controlledPhase second := by
  unfold controlledPhase
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext basis
  by_cases h : basis = 3
  · simp [h, mul_add, add_mul, Complex.exp_add]
  · simp [h]

/-- Zero angle switches the entangling block off. -/
theorem controlledPhase_zero : controlledPhase 0 = 1 := by
  simp [controlledPhase, Matrix.diagonal_one]

/-- At normalized angle one the relaxed block is the computational-basis CZ gate. -/
theorem controlledPhase_one :
    controlledPhase 1 = Matrix.diagonal (fun basis : Fin 4 => if basis = 3 then -1 else 1) := by
  simp [controlledPhase, Complex.exp_pi_mul_I]

end QatlibQuantumCircuits.CoherentStart22
