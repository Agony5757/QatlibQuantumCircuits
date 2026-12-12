module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Period-two survival in logical randomized benchmarking

Ceasura and collaborators, arXiv:2212.05488v1, §III and Figures 1–2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OscillatingRb22

/-- Two successive applications of an involutory carried error are undone. -/
theorem carried_error_two_steps {G : Type*} [Monoid G] (error : G) (involution : error * error = 1)
    (m : ℕ) : error ^ (m + 2) = error ^ m := by
  rw [pow_add, pow_two, involution, mul_one]

/-- Three alternating survival values rule out a single exponential with an offset
and a nonnegative per-step decay factor. -/
theorem alternating_not_nonnegative_decay (offset amplitude rate : ℝ) (hn : 0 ≤ rate)
    (start : offset + amplitude = 1) (drop : offset + amplitude * rate = 0) :
    offset + amplitude * rate ^ 2 ≠ 1 := by
  intro recovery
  have step : amplitude * (rate - 1) = -1 := by linarith
  have step₂ : amplitude * (rate - 1) * rate = 1 := by nlinarith only [drop, recovery]
  rw [step] at step₂
  linarith

end QatlibQuantumCircuits.OscillatingRb22
