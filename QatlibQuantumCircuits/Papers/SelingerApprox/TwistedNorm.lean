module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! # Coefficient and parity conditions in a Clifford+T norm equation

Selinger, arXiv:1212.6253v2, Lemma 21 and Eq. (28).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SelingerApprox

/-- The scaled norm remainder has the rational and irrational coefficients
in Eq. (28) for any real square root of two. -/
theorem norm_remainder (s B a b c d : ℝ) (root : s ^ 2 = 2) :
    B - (a + b * s) ^ 2 - (c + d * s) ^ 2 =
      (B - a ^ 2 - 2 * b ^ 2 - c ^ 2 - 2 * d ^ 2) - (2 * a * b + 2 * c * d) * s := by
  linear_combination -(b ^ 2 + d ^ 2) * root

/-- For an even integer budget, the rational coefficient of the scaled
norm remainder is odd exactly when the two integer components sum to an odd value. -/
theorem rational_parity (B a b c d : ℤ) (evenBudget : (B : ZMod 2) = 0) :
    ((B - a ^ 2 - 2 * b ^ 2 - c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod 2) =
      ((a + c : ℤ) : ZMod 2) := by
  have square : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have flip : ∀ x y : ZMod 2, 0 - x - y = x + y := by decide
  have two : ((2 : ℤ) : ZMod 2) = 0 := by decide
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, evenBudget, two, zero_mul,
    sub_zero, square]
    using flip (a : ZMod 2) (c : ZMod 2)

end QatlibQuantumCircuits.SelingerApprox
