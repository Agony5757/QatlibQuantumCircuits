module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The finite address-register sum in the active QRAM Down phase. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.ActiveQram18

/-- Address qubit sum displayed in the resource analysis of the Down phase. -/
def addressCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (n - k - 1) * 2 ^ k

/-- Adding one level gives the recurrence equal to twice the previous sum plus the previous
depth. -/
theorem addressCount_succ (n : ℕ) :
    addressCount (n + 1) = n + 2 * addressCount n := by
  rw [addressCount, Finset.sum_range_succ', addressCount, Finset.mul_sum]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_cancel]
  conv_lhs => rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_sub_add_right, pow_succ]
  ring

/-- The reported finite sum plus the depth plus one is exactly the number of leaves. -/
theorem addressCount_exact (n : ℕ) : addressCount n + n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [addressCount]
  | succ n ih =>
    rw [addressCount_succ, pow_succ, ← ih]
    omega

end QatlibQuantumCircuits.ActiveQram18
