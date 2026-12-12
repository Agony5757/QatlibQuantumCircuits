module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.Basic

/-! # Absorbing leaves in a tensor pre-contraction

Cam and Martiel, arXiv:2305.02669v1, §2, Definition 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxPrecontract23

open scoped BigOperators

/-- The two possible absorption orders for two leaves meeting a common tensor agree on
each remaining free label. -/
theorem absorb_two_leaves {R A B W : Type*} [CommSemiring R] [Fintype A] [Fintype B]
    (core : A → B → W → R) (left : A → R) (right : B → R) (w : W) :
    (∑ a, (∑ b, core a b w * right b) * left a) =
      ∑ b, (∑ a, core a b w * left a) * right b := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => mul_right_comm (core a b w) _ _

end QatlibQuantumCircuits.ZxPrecontract23
