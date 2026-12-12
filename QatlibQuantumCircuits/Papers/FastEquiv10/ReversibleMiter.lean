module

public import Mathlib.Algebra.Group.Basic

/-! # Equivalence of the four reversible miters

Yamashita and Markov, arXiv:0909.4119v3, §3.2, Definition 1.
A reversible miter compares two invertible operations by composing
either with either inverse in both orders.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FastEquiv10

/-- Any of the four reversible miters has identity action exactly
when the original two operations agree. -/
theorem reversible_miters_iff {G : Type*} [Group G] (first second : G) :
    (first * second⁻¹ = 1 ↔ first = second) ∧
    (second⁻¹ * first = 1 ↔ first = second) ∧
    (second * first⁻¹ = 1 ↔ first = second) ∧
    (first⁻¹ * second = 1 ↔ first = second) := by
  simp [mul_inv_eq_one, inv_mul_eq_one, eq_comm]

/-- Matching leading factors cancel from an inverse-on-the-left miter. -/
theorem reversible_miter_cancel_prefix {G : Type*} [Group G]
    (common left right : G) :
    (common * left)⁻¹ * (common * right) = left⁻¹ * right := by
  rw [mul_inv_rev, mul_assoc, ← mul_assoc common⁻¹, inv_mul_cancel, one_mul]

end QatlibQuantumCircuits.FastEquiv10
