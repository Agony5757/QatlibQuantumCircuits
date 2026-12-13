module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Int.Basic

/-! # Boolean derivative in the phase-oracle teleportation correction

arXiv:2505.20265v1, phase lookup and recursive Pauli correction.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TeleportQram25

/-- The signed basis amplitude of a Boolean phase lookup. -/
def phase (bit : Bool) : ℤ := if bit then -1 else 1

/-- The Boolean derivative of an address table along a chosen shift. -/
def derivative {A : Type*} (shift : A → A) (table : A → Bool) (x : A) : Bool :=
  Bool.xor (table x) (table (shift x))

/-- Conjugating an address shift by a phase lookup introduces exactly
the phase from the Boolean derivative of its database. -/
theorem derivative_correction {A : Type*} (shift : A → A) (table : A → Bool) (x : A) :
    phase (table x) * phase (table (shift x)) = phase (derivative shift table x) := by
  unfold phase derivative
  cases table x <;> cases table (shift x) <;> decide

/-- Applying the same derivative twice along an involutive address
shift gives the identically zero Boolean function. -/
theorem repeated_direction_zero {A : Type*} (shift : A → A) (h : Function.Involutive shift)
    (table : A → Bool) (x : A) : derivative shift (derivative shift table) x = false := by
  simp only [derivative, h x]
  cases table x <;> cases table (shift x) <;> rfl

end QatlibQuantumCircuits.TeleportQram25
