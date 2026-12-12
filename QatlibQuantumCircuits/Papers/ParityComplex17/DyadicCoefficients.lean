module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

/-! # Dyadic parity-basis coefficients of integer-valued functions

Amy, Azimzadeh and Mosca, arXiv:1712.01859v2, Proposition 2.6 and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParityComplex17

/-- The sign character associated with a binary parity. -/
def signCharacter {n : ℕ} (y x : Fin n → ZMod 2) : ℤ :=
  if y ⬝ᵥ x = 0 then 1 else -1

/-- Standard Walsh coefficient in the sign-character basis. -/
noncomputable def walshCoefficient {n : ℕ} (k : (Fin n → ZMod 2) → ℤ)
    (y : Fin n → ZMod 2) : ℚ :=
  ((∑ x : Fin n → ZMod 2, k x * signCharacter y x : ℤ) : ℚ) / 2 ^ n

/-- A Walsh coefficient of an integer-valued function has an integer numerator
over the dyadic denominator `2^n`. -/
theorem walsh_dyadic {n : ℕ} (k : (Fin n → ZMod 2) → ℤ) (y : Fin n → ZMod 2) :
    ∃ z : ℤ, walshCoefficient k y * 2 ^ n = z := by
  refine ⟨∑ x : Fin n → ZMod 2, k x * signCharacter y x, ?_⟩
  unfold walshCoefficient
  field_simp

/-- Converting the nonconstant sign coefficient to the bit-valued parity basis
multiplies it by `-2`, so its denominator still divides `2^n`. -/
theorem parity_dyadic {n : ℕ} (k : (Fin n → ZMod 2) → ℤ) (y : Fin n → ZMod 2) :
    ∃ z : ℤ, (-2 * walshCoefficient k y) * 2 ^ n = z := by
  obtain ⟨z, hz⟩ := walsh_dyadic k y
  refine ⟨-2 * z, ?_⟩
  rw [mul_assoc, hz]
  norm_cast

end QatlibQuantumCircuits.ParityComplex17
