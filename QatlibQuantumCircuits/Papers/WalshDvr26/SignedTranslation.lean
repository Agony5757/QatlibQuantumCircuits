module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Complement conjugation of a constant shift in the Walsh QROM basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.WalshDvr26

/-- The parity-controlled complement of a fixed-width address word. -/
def flip (bits : ℕ) (parity : Bool) (word : ZMod (2 ^ bits)) : ZMod (2 ^ bits) :=
  if parity then -word - 1 else word

/-- Two parity-controlled complements combine as the XOR of their control parity bits. -/
theorem flip_compose (bits : ℕ) (p q : Bool) (word : ZMod (2 ^ bits)) :
    flip bits p (flip bits q word) = flip bits (p ^^ q) word := by
  cases p <;> cases q <;> simp [flip]

/-- Conjugating a fixed-width translation by the controlled complement gives the exact signed
translation on every word. -/
theorem parity_signed_translation (bits : ℕ) (parity : Bool) (word amount : ZMod (2 ^ bits)) :
    flip bits parity (flip bits parity word + amount) =
      word + (if parity then -amount else amount) := by
  cases parity
  · rfl
  · simp only [flip, ite_true]
    abel

end QatlibQuantumCircuits.WalshDvr26
