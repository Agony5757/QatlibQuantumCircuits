module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Qutrit populations from the calibrated swapped-readout system

Kononenko and collaborators, arXiv:2009.00599v2, Supplemental Material, Eqs. (S1)–(S4).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QutritCtl21

/-- Voltage before a swap on the first two levels, with the third level held fixed. -/
theorem first_voltage_difference (v₀ v₁ v₂ p₀ p₁ p₂ : ℝ) :
    (v₁ * p₀ + v₀ * p₁ + v₂ * p₂) - (v₀ * p₀ + v₁ * p₁ + v₂ * p₂) =
      (v₁ - v₀) * (p₀ - p₁) := by ring

/-- With distinct calibration contrasts and normalized populations, the two
swapped voltage differences recover the population of the first level. -/
theorem population_zero_from_swaps (v₀ v₁ v₂ p₀ p₁ p₂ : ℝ)
    (h₁ : v₁ ≠ v₀) (h₂ : v₂ ≠ v₀) (total : p₀ + p₁ + p₂ = 1) :
    (1 + ((v₁ * p₀ + v₀ * p₁ + v₂ * p₂) - (v₀ * p₀ + v₁ * p₁ + v₂ * p₂)) / (v₁ - v₀) +
      ((v₂ * p₀ + v₁ * p₁ + v₀ * p₂) - (v₀ * p₀ + v₁ * p₁ + v₂ * p₂)) / (v₂ - v₀)) / 3 =
        p₀ := by
  have second : (v₂ * p₀ + v₁ * p₁ + v₀ * p₂) - (v₀ * p₀ + v₁ * p₁ + v₂ * p₂) =
      (v₂ - v₀) * (p₀ - p₂) := by ring
  rw [first_voltage_difference, second, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h₁),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h₂)]
  linarith

end QatlibQuantumCircuits.QutritCtl21
