module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Pi

/-! # Uniform-address flip count

arXiv:1201.2250v1, Fig. 1 and average control operations.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.RobustMemory12

/-- The number of times an address bit changes a node starting on its left branch. -/
def flips {I : Type*} [Fintype I] (address : I → Bool) : ℕ :=
  ∑ i, (address i).toNat

/-- Complementary addresses together require exactly one flip per level. -/
theorem complementary_flips {I : Type*} [Fintype I] (address : I → Bool) :
    flips address + flips (fun i => !(address i)) = Fintype.card I := by
  unfold flips
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : I, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (address i).toNat + (!(address i)).toNat = 1
      cases address i <;> rfl
    _ = _ := by simp

/-- Across every equally weighted address, the exact doubled flip total
is the number of widths times the number of addresses. -/
theorem doubled_uniform_total {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ a : I → Bool, flips a) + (∑ a : I → Bool, flips a) =
      Fintype.card (I → Bool) * Fintype.card I := by
  let complement : (I → Bool) ≃ (I → Bool) :=
    { toFun := fun a i => !(a i)
      invFun := fun a i => !(a i)
      left_inv := by intro a; funext i; simp
      right_inv := by intro a; funext i; simp }
  have h := Fintype.sum_equiv complement (fun a => flips a) (fun a => flips (complement a))
    (by intro a; simp [complement])
  calc
    _ = (∑ a : I → Bool, flips a) + (∑ a : I → Bool, flips (complement a)) := by
      exact congrArg ((∑ a : I → Bool, flips a) + ·) h
    _ = ∑ a : I → Bool, Fintype.card I := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      exact complementary_flips a
    _ = _ := by simp

end QatlibQuantumCircuits.RobustMemory12
