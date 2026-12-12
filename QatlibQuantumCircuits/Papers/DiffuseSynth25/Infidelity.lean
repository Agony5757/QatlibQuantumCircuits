module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Phase invariance of trace infidelity

Fürrutter et al., arXiv:2506.01666v3, §II.A, Eq. (1).
The trace here is parameterized by the relative transition matrix.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DiffuseSynth25

variable {ι : Type*} [Fintype ι]

/-- The compilation infidelity for a relative matrix with basis size `card ι`. -/
noncomputable def infidelity (relative : Matrix ι ι ℂ) : ℝ :=
  1 - Complex.normSq (Matrix.trace relative) / (Fintype.card ι : ℝ) ^ 2

/-- A scalar of unit squared norm leaves the trace infidelity unchanged. -/
theorem infidelity_phase (relative : Matrix ι ι ℂ) (phase : ℂ)
    (unit : Complex.normSq phase = 1) :
    infidelity (phase • relative) = infidelity relative := by
  rw [infidelity, infidelity, Matrix.trace_smul, smul_eq_mul, Complex.normSq_mul, unit, one_mul]

/-- An identity relative transition on a nonempty basis has zero compilation infidelity. -/
theorem infidelity_one [DecidableEq ι] [Nonempty ι] :
    infidelity (1 : Matrix ι ι ℂ) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [infidelity, Matrix.trace_one, Complex.normSq_natCast, ← pow_two,
    div_self (pow_ne_zero _ hn), sub_self]

end QatlibQuantumCircuits.DiffuseSynth25
