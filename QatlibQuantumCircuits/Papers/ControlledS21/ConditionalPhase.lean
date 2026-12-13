module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # Exact phases of the controlled S gate

Garion and collaborators, arXiv:2007.08532v2, §I and the controlled-phase gate construction.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ControlledS21

/-- A phase enabled only by the joint one-one computational state. -/
def conditionalPhase (phase : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = (1, 1) then phase else 1)

/-- Two controlled phases on the same two wires multiply their selected phases. -/
theorem phase_product (a b : ℂ) :
    conditionalPhase a * conditionalPhase b = conditionalPhase (a * b) := by
  unfold conditionalPhase
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = (1, 1) <;> simp [h]

/-- The controlled S square gives precisely controlled Z. -/
theorem cs_square_cz : conditionalPhase Complex.I ^ 2 = conditionalPhase (-1) := by
  rw [pow_two, phase_product, Complex.I_mul_I]

end QatlibQuantumCircuits.ControlledS21
