module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Recovering the two error classes from total error and bias

Claes and Puri, arXiv:2206.00009v1, Eqs. (3)–(7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CxBias22

/-- The average gate infidelity is dimension over dimension plus one times
the total nonidentity error probability. -/
theorem fidelity_from_error_partition (dimension phase bitFlip : ℝ)
    (h : dimension + 1 ≠ 0) :
    1 - (dimension * (1 - phase - bitFlip) + 1) / (dimension + 1) =
      dimension / (dimension + 1) * (phase + bitFlip) := by
  field_simp
  ring

/-- Total nonidentity error and a finite bias recover the nondephasing and
dephasing error weights when the total and the nondephasing weight are nonzero. -/
theorem reconstruct_error_partition (phase bitFlip : ℝ)
    (hb : bitFlip ≠ 0) (ht : phase + bitFlip ≠ 0) :
    (phase + bitFlip) / (1 + phase / bitFlip) = bitFlip ∧
      (phase / bitFlip) * ((phase + bitFlip) / (1 + phase / bitFlip)) = phase := by
  have denominator : 1 + phase / bitFlip = (phase + bitFlip) / bitFlip := by
    rw [add_div, div_self hb, add_comm]
  have first : (phase + bitFlip) / (1 + phase / bitFlip) = bitFlip := by
    rw [denominator, div_div_eq_mul_div, mul_div_cancel_left₀ _ ht]
  exact ⟨first, by rw [first, div_mul_cancel₀ _ hb]⟩

end QatlibQuantumCircuits.CxBias22
