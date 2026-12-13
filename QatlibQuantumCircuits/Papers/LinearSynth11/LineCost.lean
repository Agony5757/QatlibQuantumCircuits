module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Basic

/-! Symmetric separation costs for gates on a linear nearest-neighbor architecture. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.LinearSynth11

/-- The number of wire positions strictly between the two endpoints. -/
def nearestCost (control target : ℕ) : ℕ :=
  max control target - min control target - 1

/-- The intervening-wire count is symmetric in the two distinct line indices. -/
theorem nearestCost_symm (control target : ℕ) :
    nearestCost control target = nearestCost target control := by
  simp [nearestCost, max_comm, min_comm]

/-- For distinct lines, that count vanishes exactly for adjacency in either order. -/
theorem zero_nearestCost_iff (control target : ℕ) (hdistinct : control ≠ target) :
    nearestCost control target = 0 ↔ control + 1 = target ∨ target + 1 = control := by
  unfold nearestCost
  omega

/-- Twice that count gives the reported forward-and-return scalar accounting. -/
theorem nearestCost_round_trip (control target : ℕ) (h : control < target) :
    2 * nearestCost control target = 2 * (target - (control + 1)) := by
  rw [nearestCost, max_eq_right (Nat.le_of_lt h), min_eq_left (Nat.le_of_lt h)]
  omega

/-- The printed signed expression in §2 distinguishes two orientations of the same adjacent pair. -/
theorem printed_adjacent_difference :
    Int.natAbs (0 - 1 - 1) = 2 ∧ Int.natAbs (1 - 0 - 1) = 0 := by
  decide

end QatlibQuantumCircuits.LinearSynth11
