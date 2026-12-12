module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring

/-! # Log-slope of the spin-qubit power spectrum

Zhang and Wang, arXiv:1810.07914v2, Figure 1 and Eq. (1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpinSpectra19

/-- The positive-frequency power-law spectrum of the model. -/
noncomputable def spectrum (amplitude frequency unit exponent : ℝ) : ℝ :=
  amplitude / (frequency * unit) ^ exponent

/-- On the log scale, the model has slope minus the exponent. -/
theorem log_spectrum {amplitude frequency unit exponent : ℝ}
    (ha : 0 < amplitude) (hf : 0 < frequency) (hu : 0 < unit) :
    Real.log (spectrum amplitude frequency unit exponent) =
      Real.log amplitude - exponent * (Real.log frequency + Real.log unit) := by
  rw [spectrum, Real.log_div ha.ne' (Real.rpow_pos_of_pos (mul_pos hf hu) _).ne',
    Real.log_rpow (mul_pos hf hu), Real.log_mul hf.ne' hu.ne']

/-- A two-frequency log difference eliminates the unknown amplitude and units. -/
theorem log_spectrum_difference {amplitude first second unit exponent : ℝ}
    (ha : 0 < amplitude) (hf : 0 < first) (hs : 0 < second) (hu : 0 < unit) :
    Real.log (spectrum amplitude first unit exponent) -
      Real.log (spectrum amplitude second unit exponent) =
      exponent * (Real.log second - Real.log first) := by
  rw [log_spectrum ha hf hu, log_spectrum ha hs hu]
  ring

end QatlibQuantumCircuits.SpinSpectra19
