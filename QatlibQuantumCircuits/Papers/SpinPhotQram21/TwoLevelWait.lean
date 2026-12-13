module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # Two-level mean wait for heralded QRAM setup

arXiv:2103.07623v1, §III B, Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpinPhotQram21

/-- Right side of the two-level restart expectation. -/
noncomputable def restart (p q t u reset wait : ℝ) : ℝ :=
  p * q * (t + u) + (1 - p) * (wait + t + reset) +
    p * (1 - q) * (wait + t + u + reset)

/-- When the full-attempt success probability is nonzero, the renewal
equation gives the stated closed form for mean waiting time. -/
theorem wait_closed_form (p q t u reset wait : ℝ) (h : p * q ≠ 0) :
    wait = restart p q t u reset wait ↔
      wait = (t + p * u + (1 - p * q) * reset) / (p * q) := by
  unfold restart
  rw [eq_div_iff h]
  constructor
  · intro recur
    linear_combination recur
  · intro exactWait
    linear_combination exactWait

end QatlibQuantumCircuits.SpinPhotQram21
