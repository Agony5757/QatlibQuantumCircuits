module

public import QatlibQuantumCircuits.Papers.Qfast21.PhaseAlignment
import Mathlib.Tactic.Linarith

/-! # Phase alignment of the two-dimensional braid overlap

The Fibonacci compiling article arXiv:2501.01746v4, Eq. (3),
uses the absolute trace overlap in its global-phase-invariant objective.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FibBraidSk25

/-- The normalized trace gap used in the phase-invariant distance. -/
noncomputable def traceGap (overlap : ℂ) : ℝ :=
  1 - ‖overlap‖ / 2

/-- The normalized real trace gap before choosing the global phase. -/
noncomputable def phasedGap (overlap phase : ℂ) : ℝ :=
  1 - (overlap * phase).re / 2

/-- Multiplying the overlap by a unit phase leaves the trace gap unchanged. -/
theorem traceGap_mul_unit (overlap phase : ℂ) (unit : ‖phase‖ = 1) :
    traceGap (overlap * phase) = traceGap overlap := by
  simp [traceGap, unit]

/-- Choosing an appropriate unit phase realizes the absolute-trace gap
and minimizes the real-trace gap over all unit phases. -/
theorem traceGap_attained (overlap : ℂ) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ phasedGap overlap phase = traceGap overlap ∧
      ∀ other : ℂ, ‖other‖ = 1 → phasedGap overlap phase ≤ phasedGap overlap other := by
  obtain ⟨phase, unit, aligned⟩ := Qfast21.exists_aligning_phase overlap
  refine ⟨phase, unit, ?_, ?_⟩
  · simp only [phasedGap, traceGap, aligned]
  · intro other otherUnit
    have bound := Qfast21.real_overlap_le overlap other otherUnit
    unfold phasedGap
    rw [aligned]
    linarith

end QatlibQuantumCircuits.FibBraidSk25
