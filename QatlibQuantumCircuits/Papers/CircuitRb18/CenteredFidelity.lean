module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Module.BigOperators

/-! # Mean fidelity on a common fixed direction and its centered components

Carignan-Dugas, Boone, Wallman and Emerson, arXiv:1804.01122v2, §I, Eqs. (6)–(7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CircuitRb18

open scoped BigOperators InnerProductSpace

/-- A common fixed reference direction contributes its squared length to the
average overlap. Centering cancels both mixed terms under weighted averaging. -/
theorem average_centered_overlap {I V : Type*} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (weight : I → ℝ) (deviation : I → V) (center : V)
    (ideal actual : V →ₗ[ℝ] V) (total : ∑ i, weight i = 1)
    (zeroMean : ∑ i, weight i • deviation i = 0)
    (fixedIdeal : ideal center = center) (fixedActual : actual center = center) :
    (∑ i, weight i * ⟪ideal (center + deviation i), actual (center + deviation i)⟫_ℝ) =
      ⟪center, center⟫_ℝ + ∑ i, weight i * ⟪ideal (deviation i), actual (deviation i)⟫_ℝ := by
  have rightCross : (∑ i, weight i * ⟪center, actual (deviation i)⟫_ℝ) = 0 := by
    calc
      _ = ⟪center, actual (∑ i, weight i • deviation i)⟫_ℝ := by
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
      _ = 0 := by rw [zeroMean, map_zero, inner_zero_right]
  have leftCross : (∑ i, weight i * ⟪ideal (deviation i), center⟫_ℝ) = 0 := by
    calc
      _ = ⟪ideal (∑ i, weight i • deviation i), center⟫_ℝ := by
        simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
      _ = 0 := by rw [zeroMean, map_zero, inner_zero_left]
  simp only [map_add, fixedIdeal, fixedActual, inner_add_left, inner_add_right, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul, leftCross, rightCross, add_zero, zero_add]

end QatlibQuantumCircuits.CircuitRb18
