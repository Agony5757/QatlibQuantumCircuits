module

public import Mathlib.Data.Bool.Basic

/-! # Dual-rail encoded conditional swap

arXiv:2310.08288v3, logical rails and Fig. 2(g).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CavityQram23

/-- The two one-photon logical states on their occupancy bits. -/
def encode (bit : Bool) : Bool × Bool := (!bit, bit)

/-- Exactly one rail is occupied in the encoded subspace. -/
def valid (rails : Bool × Bool) : Bool := Bool.xor rails.1 rails.2

/-- The two rail-wise physical swaps with a shared control. -/
def swapRails (active : Bool) (a b : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  let top := if active then (b.1, a.1) else (a.1, b.1)
  let bottom := if active then (b.2, a.2) else (a.2, b.2)
  ((top.1, bottom.1), (top.2, bottom.2))

/-- Executing the controlled swap on each rail gives the same encoded
results as the logical controlled swap. -/
theorem swap_encoded (active a b : Bool) :
    swapRails active (encode a) (encode b) =
      if active then (encode b, encode a) else (encode a, encode b) := by
  cases active <;> rfl

/-- A single loss of the occupied rail produces vacuum outside the
encoded subspace, while the encoded states satisfy the occupancy test. -/
theorem encoded_and_vacuum (bit : Bool) :
    valid (encode bit) = true ∧ valid (false, false) = false := by
  cases bit <;> decide

end QatlibQuantumCircuits.CavityQram23
