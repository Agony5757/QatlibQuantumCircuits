module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Equiv.Defs

/-! # Basis permutation of an out-of-place sum

Trisetyarso, Van Meter and Itoh, arXiv:0901.3901v1, p. 1 and Fig. 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OutplaceMbqc09

/-- Extend the zero-target sum to all targets by translation in the
sum register. Finite modular words instantiate the additive group. -/
def addIntoTarget {G : Type*} [AddGroup G] : (G × G × G) ≃ (G × G × G) where
  toFun v := (v.1, v.2.1, v.2.2 + (v.1 + v.2.1))
  invFun v := (v.1, v.2.1, v.2.2 - (v.1 + v.2.1))
  left_inv := by
    rintro ⟨a, b, c⟩
    simp
  right_inv := by
    rintro ⟨a, b, c⟩
    simp

/-- With an initially zero sum register the source operands are preserved
while the third register holds their sum. -/
theorem zero_target {G : Type*} [AddGroup G] (a b : G) :
    addIntoTarget (a, b, 0) = (a, b, a + b) := by
  simp [addIntoTarget]

/-- The inverse preserves the two operands and returns the computed
sum register to zero. -/
theorem clean_target {G : Type*} [AddGroup G] (a b : G) :
    addIntoTarget.symm (a, b, a + b) = (a, b, 0) := by
  rw [← zero_target]
  exact addIntoTarget.symm_apply_apply (a, b, 0)

end QatlibQuantumCircuits.OutplaceMbqc09
