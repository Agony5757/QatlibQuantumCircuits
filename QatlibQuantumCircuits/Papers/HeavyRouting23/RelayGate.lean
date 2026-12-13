module

public import Mathlib.Data.List.Basic

/-! The swap–gate–swap primitive for adjacent vertices of a line graph. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.HeavyRouting23

/-- Swap the first payload to the junction, apply the nearby gate and return the junction. -/
def relay {A : Type*} (gate : A × A → A × A) (state : A × A × A) : A × A × A :=
  let firstSwap := (state.2.1, state.1, state.2.2)
  let result := gate (firstSwap.2.1, firstSwap.2.2)
  let afterGate := (firstSwap.1, result.1, result.2)
  (afterGate.2.1, afterGate.1, afterGate.2.2)

/-- For arbitrary local gate payload and arbitrary junction state, the three operations apply
the edge-node transform and preserve the junction. -/
theorem relay_action {A : Type*} (gate : A × A → A × A) (left mid right : A) :
    relay gate (left, mid, right) = ((gate (left, right)).1, mid, (gate (left, right)).2) :=
  rfl

/-- In the edge-by-edge reduction each adjacent pair contributes two swaps to the schedule. -/
def swapOverhead : List Bool → ℕ
  | [] => 0
  | isBinary :: rest => (if isBinary then 2 else 0) + swapOverhead rest

/-- Replacing each binary tag by the two-SWAP relay contributes exactly twice the binary
interaction count in the modeled schedule. -/
theorem swapOverhead_exact (gates : List Bool) :
    swapOverhead gates = 2 * (gates.filter id).length := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
    cases gate <;> simp [swapOverhead, ih, Nat.mul_succ, Nat.add_comm]

end QatlibQuantumCircuits.HeavyRouting23
