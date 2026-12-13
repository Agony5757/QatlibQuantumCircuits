module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Two-qubit interleaved error rate

Gaebler and collaborators, arXiv:1203.3733v2, Eqs. (3)–(4).
-/

@[expose] public section

namespace QatlibQuantumCircuits.MultiQubitRb12

/-- Multiplication of independent depolarizing survival factors gives
the exact combined error. -/
theorem combine_error (reference gate : ℝ) :
    (3 / 4) * (1 - (1 - 4 * reference / 3) * (1 - 4 * gate / 3)) =
      reference + gate - (4 / 3) * reference * gate := by
  ring

/-- The interleaved-to-reference ratio recovers the gate error whenever
the reference survival factor is nonzero. -/
theorem recover_gate (reference gate combined : ℝ)
    (h : 1 - 4 * combined / 3 = (1 - 4 * reference / 3) * (1 - 4 * gate / 3))
    (hReference : 1 - 4 * reference / 3 ≠ 0) :
    (3 / 4) * (1 - (1 - 4 * combined / 3) / (1 - 4 * reference / 3)) = gate := by
  rw [h, mul_comm (1 - 4 * reference / 3), mul_div_cancel_right₀ _ hReference]
  ring

end QatlibQuantumCircuits.MultiQubitRb12
