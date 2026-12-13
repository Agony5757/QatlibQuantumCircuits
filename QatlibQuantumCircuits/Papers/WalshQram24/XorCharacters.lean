module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Int.Basic

/-! # Walsh phase acquired by a bitwise XOR lookup

arXiv:2405.20225v2, exact oracle action and Walsh–Hadamard construction.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.WalshQram24

/-- A Boolean Walsh character as a product of signs over its mask. -/
def character {I : Type*} (mask : Finset I) (word : I → Bool) : ℤ :=
  ∏ i ∈ mask, if word i then -1 else 1

/-- The Walsh sign of the XOR of two arbitrary output words is the
product of their signs for the same mask. -/
theorem character_xor {I : Type*} (mask : Finset I) (a b : I → Bool) :
    character mask (fun i => Bool.xor (a i) (b i)) =
      character mask a * character mask b := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (if Bool.xor (a i) (b i) then (-1 : ℤ) else 1) =
    (if a i then -1 else 1) * (if b i then -1 else 1)
  cases a i <;> cases b i <;> decide

/-- A lookup data word defines the phase under the corresponding mask
and that phase is a sign whose square is one. -/
theorem character_sq {I : Type*} (mask : Finset I) (word : I → Bool) :
    character mask word ^ 2 = 1 := by
  rw [pow_two, ← character_xor]
  unfold character
  simp

end QatlibQuantumCircuits.WalshQram24
