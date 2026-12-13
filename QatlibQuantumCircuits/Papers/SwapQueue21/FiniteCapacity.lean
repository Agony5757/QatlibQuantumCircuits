module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite-capacity stationary weight and its unit-load value. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.SwapQueue21

/-- Normalized geometric stationary weight of a full queue. -/
noncomputable def fullWeight (capacity : ℕ) (load : ℝ) : ℝ :=
  load ^ capacity / ∑ i ∈ Finset.range (capacity + 1), load ^ i

/-- The normalized finite geometric weight equals the quotient in Eq. (2) whenever that
quotient has a nonzero denominator. -/
theorem fullWeight_closed (capacity : ℕ) (load : ℝ)
    (h : 1 - load ^ (capacity + 1) ≠ 0) :
    fullWeight capacity load = load ^ capacity * (1 - load) / (1 - load ^ (capacity + 1)) := by
  have hgeo := geom_sum_mul_neg load (capacity + 1)
  have hsum : (∑ i ∈ Finset.range (capacity + 1), load ^ i) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hgeo
    exact h hgeo.symm
  unfold fullWeight
  apply (div_eq_div_iff hsum h).mpr
  rw [← hgeo]
  ring

/-- Evaluating the normalized finite weights at load one produces one over capacity plus one. -/
theorem fullWeight_unit_load (capacity : ℕ) :
    fullWeight capacity 1 = 1 / ((capacity : ℝ) + 1) := by
  simp [fullWeight]

end QatlibQuantumCircuits.SwapQueue21
