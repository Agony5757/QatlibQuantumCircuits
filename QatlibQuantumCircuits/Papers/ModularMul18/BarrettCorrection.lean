module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! # Single-subtraction correction after approximate reduction

arXiv:1801.01081v1, §5.1, Eqs. (38)–(39).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ModularMul18

/-- A candidate in the doubled modulus interval needs at most
one additional subtraction. -/
def correctOnce (modulus candidate : ℤ) : ℤ :=
  if candidate < modulus then candidate else candidate - modulus

/-- The corrected remainder is exactly the Euclidean remainder in the
source's candidate interval. -/
theorem correct_candidate (modulus candidate : ℤ) (h : 0 ≤ candidate)
    (hUpper : candidate < 2 * modulus) :
    correctOnce modulus candidate = candidate % modulus := by
  unfold correctOnce
  by_cases hs : candidate < modulus
  · rw [ite_eq_left hs, Int.emod_eq_of_lt h hs]
  · rw [ite_eq_right hs]
    have h₀ : 0 ≤ candidate - modulus := by omega
    have h₁ : candidate - modulus < modulus := by omega
    nth_rw 2 [show candidate = (candidate - modulus) + 1 * modulus by ring]
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h₀ h₁]

/-- A bounded intermediate value obtained by subtracting a multiple
of the modulus recovers exactly the original product residue. -/
theorem corrected_product (modulus product approx : ℤ)
    (h₀ : 0 ≤ product - approx * modulus) (h₁ : product - approx * modulus < 2 * modulus) :
    correctOnce modulus (product - approx * modulus) = product % modulus := by
  rw [correct_candidate _ _ h₀ h₁, sub_eq_add_neg, ← neg_mul, Int.add_mul_emod_self_right]

end QatlibQuantumCircuits.ModularMul18
