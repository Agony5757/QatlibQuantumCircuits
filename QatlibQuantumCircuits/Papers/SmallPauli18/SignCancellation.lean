module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Sign cancellation in a finite Pauli twirl

Cai and Benjamin, arXiv:1807.04973v3, §III D, Eqs. (4)–(6).
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.SmallPauli18

/-- An invariant weight and a sign-flipping permutation annihilate the
off-diagonal coefficient summed over the twirling set. -/
theorem weighted_sign_cancels {W : Type*} [Fintype W] (flip : W ≃ W)
    (weight sign : W → ℝ) (hw : ∀ w, weight (flip w) = weight w)
    (hs : ∀ w, sign (flip w) = -sign w) :
    ∑ w, weight w * sign w = 0 := by
  have h := Fintype.sum_equiv flip (fun w => weight w * sign w)
    (fun w => -(weight w * sign w)) (by
      intro w
      simp [hw, hs])
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The one-gate uniform twirl preserves a commuting term and kills
an anticommuting term. -/
theorem one_gate_average (a : ℝ) :
    (a + a) / 2 = a ∧ (a + -a) / 2 = 0 := by
  constructor <;> linarith

end QatlibQuantumCircuits.SmallPauli18
