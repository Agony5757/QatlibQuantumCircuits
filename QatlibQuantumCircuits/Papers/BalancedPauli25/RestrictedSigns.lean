module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.BigOperators
public import QatlibQuantumCircuits.Papers.GraphicalCss23.CssOrthogonality
public import QatlibQuantumCircuits.Papers.GraphCode24.CodewordOrthogonality

/-! # Full balanced sampling on the measured subsystem

Xu, Ding and Bao, arXiv:2509.17298v1, Theorem 2 and Appendix A.2, Eqs. (A11)–(A12).
-/

@[expose] public section

namespace QatlibQuantumCircuits.BalancedPauli25

open scoped BigOperators Matrix
open GraphicalCss23

/-- A complete balanced sample of commutation masks on the measured subsystem,
with any number of equally repeated copies, annihilates a nontrivial restricted phase. -/
theorem balanced_sign_sum_zero {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {copies : ℕ} (sample : I ≃ ((V → ZMod 2) × Fin copies)) {mask : V → ZMod 2} (different : mask ≠ 0) :
    (∑ i, paritySign (mask ⬝ᵥ (sample i).1)) = 0 := by
  classical
  calc
    _ = ∑ x : (V → ZMod 2) × Fin copies, paritySign (mask ⬝ᵥ x.1) :=
      Fintype.sum_equiv sample _ _ fun _ => rfl
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
      rw [GraphCode24.character_sum_zero mask different, nsmul_zero]

/-- Any transfer coefficient whose balanced sign sum vanishes is removed by the twirl. -/
theorem balanced_transfer_zero {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {copies : ℕ} (sample : I ≃ ((V → ZMod 2) × Fin copies)) {mask : V → ZMod 2}
    (different : mask ≠ 0) (entry : ℂ) :
    (∑ i, paritySign (mask ⬝ᵥ (sample i).1) * entry) / (Fintype.card I : ℂ) = 0 := by
  rw [← Finset.sum_mul, balanced_sign_sum_zero sample different, zero_mul, zero_div]

end QatlibQuantumCircuits.BalancedPauli25
