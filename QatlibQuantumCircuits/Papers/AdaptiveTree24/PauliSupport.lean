module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Bool.Basic

/-! Pauli support accounting after multiplication, modulo scalar phases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.AdaptiveTree24

/-- Phase-free product of one-qubit Pauli labels in binary symplectic form. -/
def multiplyLabel (a b : Bool × Bool) : Bool × Bool :=
  (a.1 ^^ b.1, a.2 ^^ b.2)

/-- The local phase-free Pauli product is the identity label precisely when its factors agree. -/
theorem equals_identity_iff (a b : Bool × Bool) :
    multiplyLabel a b = (false, false) ↔ a = b := by
  obtain ⟨ax, az⟩ := a
  obtain ⟨bx, bz⟩ := b
  cases ax <;> cases az <;> cases bx <;> cases bz <;> decide

/-- Count nonidentity local factors of a Pauli string on the given wires. -/
def weight {Q : Type*} (wires : Finset Q) (word : Q → Bool × Bool) : ℕ :=
  (wires.filter fun q => word q ≠ (false, false)).card

/-- For arbitrary finite wire sets, the full product weight is the number of differing local
labels. -/
theorem product_weight {Q : Type*} (wires : Finset Q) (a b : Q → Bool × Bool) :
    weight wires (fun q => multiplyLabel (a q) (b q)) = (wires.filter fun q => a q ≠ b q).card := by
  unfold weight
  simp [equals_identity_iff]

end QatlibQuantumCircuits.AdaptiveTree24
