module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The sum of rates in the generalized damping model

Dawkins, Wallman and Emerson, arXiv:2008.09197v1, Eq. (6) and the total dephasing rate.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DampingRb20

/-- The total transverse decay is the product of the half-relaxation factor
and the pure dephasing factor. -/
theorem transverse_decay_factor (relax pure time : ℝ) :
    Real.exp (-(relax / 2 + pure) * time) =
      Real.exp (-(relax / 2) * time) * Real.exp (-pure * time) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- For nonnegative pure dephasing and time, the transverse survival factor
is bounded above by the half-relaxation factor. -/
theorem transverse_le_relaxation {relax pure time : ℝ}
    (hp : 0 ≤ pure) (ht : 0 ≤ time) :
    Real.exp (-(relax / 2 + pure) * time) ≤ Real.exp (-(relax / 2) * time) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hp ht]

end QatlibQuantumCircuits.DampingRb20
