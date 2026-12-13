module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card

/-! # Average verification over a finite stabilizer representation

Derbyshire, Mezher, Kapourniotis and Kashefi, arXiv:2102.13044v1, §II B and §III.
-/

@[expose] public section

namespace QatlibQuantumCircuits.StabilizerRb21

open scoped BigOperators

/-- The uniform stabilizer action in a complex linear representation. -/
noncomputable def averageAction {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V]
    [Module ℂ V] (rep : G →* Module.End ℂ V) (v : V) : V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, rep g v

/-- Every stabilizer fixes the uniformly averaged vector. -/
theorem average_action_fixed {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V]
    [Module ℂ V] (rep : G →* Module.End ℂ V) (v : V) (h : G) :
    rep h (averageAction rep v) = averageAction rep v := by
  classical
  unfold averageAction
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  simp [map_mul, Module.End.mul_apply]

/-- A vector accepted by every stabilizer is recovered exactly by the average. -/
theorem average_action_of_fixed {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V]
    [Module ℂ V] (rep : G →* Module.End ℂ V) (v : V) (fixed : ∀ g : G, rep g v = v) :
    averageAction rep v = v := by
  have nonzero : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageAction]
  simp only [fixed, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ nonzero, one_smul]

/-- The average acts as a projector onto the simultaneous fixed subspace. -/
theorem average_action_idempotent {G V : Type*} [Group G] [Fintype G] [AddCommMonoid V]
    [Module ℂ V] (rep : G →* Module.End ℂ V) (v : V) :
    averageAction rep (averageAction rep v) = averageAction rep v :=
  average_action_of_fixed rep _ (average_action_fixed rep v)

end QatlibQuantumCircuits.StabilizerRb21
