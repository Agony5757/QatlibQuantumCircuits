module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar transmission and blockade efficiencies at resonance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.TimeBin14

/-- The transmission efficiency in the storage resonance model. -/
noncomputable def transmission (c : ℝ) : ℝ := 4 * c / (1 + c) ^ 2

/-- The exact deficit is the square of the impedance mismatch divided by the positive squared
denominator. -/
theorem transmission_deficit (c : ℝ) (hc : 0 ≤ c) :
    1 - transmission c = (c - 1) ^ 2 / (1 + c) ^ 2 := by
  have hden : 1 + c ≠ 0 := by linarith
  unfold transmission
  field_simp
  ring

/-- Among all nonnegative cooperativity parameters, perfect transmission holds exactly at one. -/
theorem perfect_transmission_iff (c : ℝ) (hc : 0 ≤ c) :
    transmission c = 1 ↔ c = 1 := by
  constructor
  · intro hm
    have hd := transmission_deficit c hc
    rw [hm, sub_self] at hd
    have hden : (1 + c) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hs := (div_eq_zero_iff.mp hd.symm).resolve_right hden
    have hz := eq_zero_of_pow_eq_zero hs
    linarith
  · rintro rfl
    norm_num [transmission]

/-- Substitution of the matching parameter into Eq. (9) gives Eq. (10) for nonnegative control
cooperativity. -/
theorem blockade_matched (c : ℝ) (hc : 0 ≤ c) :
    4 / (1 + 1 + 4 * c) ^ 2 = ((1 + 2 * c) ^ 2)⁻¹ := by
  have hden : 1 + 2 * c ≠ 0 := by linarith
  have hden' : 1 + 1 + 4 * c ≠ 0 := by linarith
  field_simp
  ring

end QatlibQuantumCircuits.TimeBin14
