module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Ring

/-! # Residual eigenmode phase under imperfect time reversal

Derbyshire and collaborators, arXiv:1909.01295v2, §IV B and Figure 4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AnalogueRb19

/-- For a fixed Hamiltonian eigenmode, forward evolution followed by a
different backward duration leaves the phase from their difference. -/
theorem reverse_timing_phase (energy forward backward : ℝ) :
    Complex.exp (-Complex.I * (energy : ℂ) * (forward : ℂ)) *
      Complex.exp (Complex.I * (energy : ℂ) * (backward : ℂ)) =
      Complex.exp (Complex.I * (energy : ℂ) * ((backward : ℂ) - (forward : ℂ))) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Arbitrary changes in the forward duration are removed when the
backward pulse uses exactly that same duration. -/
theorem matched_duration_cancels (energy duration : ℝ) :
    Complex.exp (-Complex.I * (energy : ℂ) * (duration : ℂ)) *
      Complex.exp (Complex.I * (energy : ℂ) * (duration : ℂ)) = 1 := by
  rw [reverse_timing_phase, sub_self, mul_zero, Complex.exp_zero]

end QatlibQuantumCircuits.AnalogueRb19
