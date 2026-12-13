module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! Exact probability average for a sign-symmetrized random-phase walk. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.IsingMaps04

/-- Mean squared population over independent equiprobable signs of the pulse amplitudes. -/
noncomputable def meanPopulation : List ℂ → ℂ → ℝ
  | [], start => Complex.normSq start
  | pulse :: rest, start =>
    (meanPopulation rest (start + pulse) + meanPopulation rest (start - pulse)) / 2

/-- Averaging the two opposite signs of an arbitrary complex step cancels the cross terms. -/
theorem balanced_step_population (start pulse : ℂ) :
    (Complex.normSq (start + pulse) + Complex.normSq (start - pulse)) / 2 =
      Complex.normSq start + Complex.normSq pulse := by
  rw [Complex.normSq_add, Complex.normSq_sub]
  ring

/-- For a finite list of arbitrary pulse amplitudes the exact mean over equiprobable
independent signs adds their individual squared norms. -/
theorem meanPopulation_exact (pulses : List ℂ) (start : ℂ) :
    meanPopulation pulses start = Complex.normSq start + (pulses.map Complex.normSq).sum := by
  induction pulses generalizing start with
  | nil => simp [meanPopulation]
  | cons pulse rest ih =>
    simp only [meanPopulation, ih, List.map_cons, List.sum_cons]
    set tail := (rest.map Complex.normSq).sum
    calc
      _ = (Complex.normSq (start + pulse) + Complex.normSq (start - pulse)) / 2 + tail := by ring
      _ = _ := by rw [balanced_step_population, add_assoc]

end QatlibQuantumCircuits.IsingMaps04
