module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith

/-! # The negative Pauli–Lindblad rate after Hadamard dephasing

Kattemölle, Gulácsi and Burkard, arXiv:2602.08464v1, Eq. (15).
-/

@[expose] public section

namespace QatlibQuantumCircuits.TwirlMemory26

/-- The Y rate computed from the positive equal X and Z eigenvalues of the twirled channel. -/
noncomputable def inferredYRate (a : ℝ) : ℝ :=
  (Real.log (Real.exp (-2 * a)) - 2 * Real.log (Real.exp (-a) * Real.cosh a)) / 4

/-- The eigenvalue expression gives the logarithmic Y rate written in Eq. (15). -/
theorem inferred_y_rate_formula (a : ℝ) : inferredYRate a = -(Real.log (Real.cosh a)) / 2 := by
  rw [inferredYRate, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne']
  simp only [Real.log_exp]
  ring

/-- At nonzero integrated dephasing, this rate is negative. -/
theorem inferred_y_rate_negative {a : ℝ} (nonzero : a ≠ 0) : inferredYRate a < 0 := by
  rw [inferred_y_rate_formula]
  linarith [Real.log_pos (Real.one_lt_cosh.mpr nonzero)]

end QatlibQuantumCircuits.TwirlMemory26
