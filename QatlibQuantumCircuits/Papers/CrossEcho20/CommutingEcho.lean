module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

/-! # Cancellation of an echo-odd commuting error channel

Colmenar, Güngördü and Kestner, arXiv:2002.11802v2, Eqs. (4)–(8).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CrossEcho20

/-- The involutory echo preserves the selected ideal action and reverses
the error component that anticommutes with the echo. -/
theorem echo_flips_error {A : Type*} [Ring A] (echo ideal err : A)
    (square : echo * echo = 1) (preserved : echo * ideal = ideal * echo)
    (reverseSign : echo * err = -(err * echo)) :
    echo * (ideal + err) * echo = ideal - err := by
  rw [mul_add, add_mul, preserved, reverseSign, mul_assoc ideal, neg_mul, mul_assoc err,
    square, mul_one, mul_one, sub_eq_add_neg]

/-- When the selected error commutes with the ideal term, its linear
contribution cancels from the product of the two opposite-sign factors. -/
theorem commuting_error_pair {A : Type*} [Ring A] (ideal err : A)
    (commutes : ideal * err = err * ideal) :
    (ideal + err) * (ideal - err) = ideal * ideal - err * err := by
  rw [add_mul, mul_sub, mul_sub, commutes]
  abel

end QatlibQuantumCircuits.CrossEcho20
