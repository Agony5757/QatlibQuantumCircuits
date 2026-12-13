module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Average infidelity under Pauli-frame scaling

Proctor and collaborators, arXiv:1702.01853v4, Appendix, Eqs. (20)–(24).
-/

@[expose] public section

namespace QatlibQuantumCircuits.GaugeRb17

/-- The average infidelity after rescaling one Pauli direction for a
Clifford that moves that direction. -/
noncomputable def scaledInfidelity (rate scale : ℝ) : ℝ :=
  (3 - rate * ((scale ^ 2 + scale + 1) / scale)) / 6

/-- The exact change relative to the identity scaling separates the
depolarization rate from the square of the frame change. -/
theorem infidelity_gap (rate scale : ℝ) (hs : scale ≠ 0) :
    scaledInfidelity rate 1 - scaledInfidelity rate scale =
      rate * (scale - 1) ^ 2 / (6 * scale) := by
  unfold scaledInfidelity
  field_simp
  ring

/-- The strict decrease for a nontrivial positive scaling holds exactly
when the depolarization rate is positive. -/
theorem strict_decrease_iff (rate scale : ℝ) (hs : 0 < scale) (hne : scale ≠ 1) :
    scaledInfidelity rate scale < scaledInfidelity rate 1 ↔ 0 < rate := by
  rw [← sub_pos, infidelity_gap _ _ hs.ne', div_pos_iff_of_pos_right (by positivity)]
  exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- At allowed rate zero the rescaling cannot produce a strict decrease. -/
theorem zero_rate_equal (scale : ℝ) :
    scaledInfidelity 0 scale = scaledInfidelity 0 1 := by
  simp [scaledInfidelity]

end QatlibQuantumCircuits.GaugeRb17
