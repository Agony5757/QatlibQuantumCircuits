module

public import QatlibQuantumCircuits.Papers.Qfast21.PhaseAlignment
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Ring

/-! # Exact phase-invariant trace criterion for unitary circuits

Sander, Burgholzer and Wille, arXiv:2410.10946v2, §IV.C, Eqs.
(14)–(16). The final intermediary matrix is unitary. The exact
criterion is the equality boundary of the numerical trace test.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MpoEquiv25

open Matrix
open scoped ComplexOrder

/-- Expand the trace of the squared identity residual in terms of the
real part of the intermediary unitary's trace. -/
theorem residual_trace {Q : Type*} [Fintype Q] [DecidableEq Q]
    (unitary : Matrix Q Q ℂ) (h : unitaryᴴ * unitary = 1) :
    ((unitary - 1)ᴴ * (unitary - 1)).trace =
      ((2 * ((Fintype.card Q : ℝ) - unitary.trace.re) : ℝ) : ℂ) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, h, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  simp only [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose]
  apply Complex.ext
  · simp
    ring
  · simp

/-- The maximal real trace forces the intermediary unitary to be the
identity matrix. -/
theorem real_trace_eq_dim_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (unitary : Matrix Q Q ℂ) (h : unitaryᴴ * unitary = 1) :
    unitary.trace.re = (Fintype.card Q : ℝ) ↔ unitary = 1 := by
  constructor
  · intro reaches
    have zero : ((unitary - 1)ᴴ * (unitary - 1)).trace = 0 := by
      rw [residual_trace _ h, reaches, sub_self, mul_zero, Complex.ofReal_zero]
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zero)
  · rintro rfl
    simp

/-- The trace magnitude equals the dimension exactly for scalar
unitaries of unit modulus. -/
theorem trace_norm_eq_dim_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (unitary : Matrix Q Q ℂ) (h : unitaryᴴ * unitary = 1) :
    ‖unitary.trace‖ = (Fintype.card Q : ℝ) ↔
      ∃ phase : ℂ, ‖phase‖ = 1 ∧ unitary = phase • (1 : Matrix Q Q ℂ) := by
  constructor
  · intro reaches
    obtain ⟨phase, normPhase, aligned⟩ := Qfast21.exists_aligning_phase unitary.trace
    have phaseNe : phase ≠ 0 := by
      intro zero
      simp [zero] at normPhase
    have unitPhase : star phase * phase = 1 := by
      have hn : Complex.normSq phase = 1 := by
        rw [Complex.normSq_eq_norm_sq, normPhase, one_pow]
      have hn' : (Complex.normSq phase : ℂ) = 1 := by exact_mod_cast hn
      simpa [Complex.normSq_eq_conj_mul_self] using hn'
    have scaledInverse : (phase • unitary)ᴴ * (phase • unitary) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        unitPhase, one_smul, h]
    have scaledTrace : (phase • unitary).trace.re = (Fintype.card Q : ℝ) := by
      rw [Matrix.trace_smul, smul_eq_mul, mul_comm, aligned, reaches]
    have identity := (real_trace_eq_dim_iff _ scaledInverse).mp scaledTrace
    refine ⟨phase⁻¹, by simp [norm_inv, normPhase], ?_⟩
    calc
      unitary = phase⁻¹ • (phase • unitary) := by
        rw [smul_smul, inv_mul_cancel₀ phaseNe, one_smul]
      _ = _ := congrArg (fun matrix : Matrix Q Q ℂ => phase⁻¹ • matrix) identity
  · rintro ⟨phase, normPhase, eq⟩
    rw [eq, Matrix.trace_smul, smul_eq_mul, norm_mul, normPhase, Matrix.trace_one]
    simp

end QatlibQuantumCircuits.MpoEquiv25
