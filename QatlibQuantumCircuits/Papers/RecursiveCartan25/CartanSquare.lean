module

public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Group

/-! # Cancelling the fixed factors of a Cartan decomposition

The recursive Cartan decomposition study arXiv:2503.19014v2, §II.B,
uses fixed subgroup factors and an abelian factor inverted by the
involution. The product considered here isolates the squared abelian factor.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RecursiveCartan25

/-- Applying the involution to the inverse cancels the right fixed factor
and reveals the square of the abelian factor up to conjugation. -/
theorem cartan_square {G : Type*} [Group G] (theta : G ≃* G) (left middle right : G)
    (leftFixed : theta left = left) (middleInverted : theta middle = middle⁻¹)
    (rightFixed : theta right = right) :
    (left * middle * right) * theta ((left * middle * right)⁻¹) =
      left * middle ^ 2 * left⁻¹ := by
  simp only [mul_inv_rev, map_mul, map_inv, leftFixed, middleInverted, rightFixed,
    inv_inv, pow_two]
  group

end QatlibQuantumCircuits.RecursiveCartan25
