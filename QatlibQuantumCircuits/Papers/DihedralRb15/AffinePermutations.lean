module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.ZMod.Basic

/-! # The affine permutation subgroup in CNOT-dihedral benchmarking

Cross, Magesan, Bishop, Smolin and Gambetta, arXiv:1510.02720v1, Lemma 1 and its affine form.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DihedralRb15

/-- An invertible binary linear transformation followed by a binary translation. -/
def affinePermutation {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (linear : V ≃ₗ[ZMod 2] V) (shift : V) : V ≃ V where
  toFun v := linear v + shift
  invFun v := linear.symm (v - shift)
  left_inv v := by simp
  right_inv v := by simp

/-- The permutation subgroup product has the affine semidirect-product law. -/
theorem affine_permutation_product {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (A B : V ≃ₗ[ZMod 2] V) (a b : V) :
    (affinePermutation B b).trans (affinePermutation A a) =
      affinePermutation (B.trans A) (A b + a) := by
  ext v
  simp [affinePermutation, map_add, add_assoc]

/-- The inverse action has the inverse linear part and the transported negative shift. -/
theorem affine_permutation_inverse {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (A : V ≃ₗ[ZMod 2] V) (a : V) :
    (affinePermutation A a).symm = affinePermutation A.symm (-A.symm a) := by
  ext v
  simp [affinePermutation, sub_eq_add_neg, map_add]

end QatlibQuantumCircuits.DihedralRb15
