module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Ideal measurement and conditional reset

Shirizly and collaborators, arXiv:2408.07677v1, Fig. 1 and the conditional-X reset in §II.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DynamicRb24

/-- The two outcomes contribute their unnormalized populations to zero
after a computational-basis measurement and conditional X. -/
noncomputable def reset (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ 0 0, 0; 0, 0] + !![ρ 1 1, 0; 0, 0]

/-- Summing the outcome branches outputs the zero state weighted by the input trace. -/
theorem reset_eq_trace (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    reset ρ = !![ρ.trace, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reset, Matrix.trace, Fin.sum_univ_two]

/-- The ideal reset preserves trace and a second reset has the same output. -/
theorem reset_trace_idempotent (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (reset ρ).trace = ρ.trace ∧ reset (reset ρ) = reset ρ := by
  have h : (reset ρ).trace = ρ.trace := by
    rw [reset_eq_trace]
    simp [Matrix.trace, Fin.sum_univ_two]
  exact ⟨h, by rw [reset_eq_trace (reset ρ), h, reset_eq_trace ρ]⟩

end QatlibQuantumCircuits.DynamicRb24
