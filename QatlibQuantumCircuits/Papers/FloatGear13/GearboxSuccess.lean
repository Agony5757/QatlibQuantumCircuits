module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Success probability of the gearbox circuit

Wiebe and Kliuchnikov, arXiv:1305.5528v3, Theorem 1.
The probability is the fourth-power sum of the effective angle.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FloatGear13

/-- Probability of the all-zero measurement branch in the gearbox model. -/
noncomputable def success (angle : ℝ) : ℝ :=
  Real.cos angle ^ 4 + Real.sin angle ^ 4

/-- The all-zero success probability is one minus twice the squared
product of sine and cosine. -/
theorem success_formula (angle : ℝ) :
    success angle = 1 - 2 * (Real.sin angle * Real.cos angle) ^ 2 := by
  calc
    _ = (Real.sin angle ^ 2 + Real.cos angle ^ 2) ^ 2 -
        2 * (Real.sin angle * Real.cos angle) ^ 2 := by unfold success; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

/-- For any effective angle, the success rate lies between one half and one. -/
theorem success_bounds (angle : ℝ) : 1 / 2 ≤ success angle ∧ success angle ≤ 1 := by
  have halfForm : 2 * success angle =
      (Real.sin angle ^ 2 + Real.cos angle ^ 2) ^ 2 +
        (Real.sin angle ^ 2 - Real.cos angle ^ 2) ^ 2 := by
    unfold success
    ring
  rw [Real.sin_sq_add_cos_sq] at halfForm
  constructor
  · linarith [sq_nonneg (Real.sin angle ^ 2 - Real.cos angle ^ 2)]
  · rw [success_formula]
    linarith [sq_nonneg (Real.sin angle * Real.cos angle)]

end QatlibQuantumCircuits.FloatGear13
