module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
public import QatlibQuantumCircuits.Papers.SkIrrep17.FiniteTwirl

/-! # The Pauli component invariant under a symmetric twirl

Tsubouchi and collaborators, arXiv:2405.07720v4, Theorem 1, Eqs. (9) and (12).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SymmTwirl24

open scoped BigOperators

/-- A component commuting with every representative survives the finite twirl. -/
theorem commuting_conjugate_sum {G A : Type*} [Group G] [Fintype G] [Semiring A]
    (rep : G →* Aˣ) (z : A) (commutes : ∀ g : G, (rep g : A) * z = z * (rep g : A)) :
    SkIrrep17.conjugateSum rep z = Fintype.card G • z := by
  classical
  have cancel (g : G) : (rep g : A) * (rep g⁻¹ : A) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have term (g : G) : (rep g : A) * z * (rep g⁻¹ : A) = z := by
    rw [commutes, mul_assoc, cancel, mul_one]
  simp only [SkIrrep17.conjugateSum, term, Finset.sum_const, Finset.card_univ]

/-- The unscrambled component contributes its original weight to a normalized mixture. -/
theorem commuting_component_average {G A : Type*} [Group G] [Fintype G] [Semiring A]
    [Module ℝ A] (rep : G →* Aˣ) (z : A) (w : ℝ)
    (commutes : ∀ g : G, (rep g : A) * z = z * (rep g : A)) :
    (w / (Fintype.card G : ℝ)) • SkIrrep17.conjugateSum rep z = w • z := by
  have nonzero : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [commuting_conjugate_sum rep z commutes, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  exact div_mul_cancel₀ w nonzero

end QatlibQuantumCircuits.SymmTwirl24
