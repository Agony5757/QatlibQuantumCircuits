module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Exact corrections to averaging powered survival estimates

Harper, Hincks, Ferrie, Flammia and Wallman, arXiv:1901.00535v1, Eqs. (9)–(10).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RbStats19

open scoped BigOperators

/-- For a centered finite perturbation, the square-power bias is exactly
the mean squared perturbation. -/
theorem square_power_bias {I : Type*} [Fintype I] (weight perturbation : I → ℝ)
    (center : ℝ) (total : ∑ i, weight i = 1)
    (meanZero : ∑ i, weight i * perturbation i = 0) :
    (∑ i, weight i * (center + perturbation i) ^ 2) =
      center ^ 2 + ∑ i, weight i * perturbation i ^ 2 := by
  have pointwise (i) : weight i * (center + perturbation i) ^ 2 =
      weight i * center ^ 2 + 2 * center * (weight i * perturbation i) +
        weight i * perturbation i ^ 2 := by ring
  simp only [pointwise, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, total,
    one_mul, meanZero, mul_zero, add_zero]

/-- For the cubic transformation, the remaining third-order correction is
the centered third moment. -/
theorem cubic_power_bias {I : Type*} [Fintype I] (weight perturbation : I → ℝ)
    (center : ℝ) (total : ∑ i, weight i = 1)
    (meanZero : ∑ i, weight i * perturbation i = 0) :
    (∑ i, weight i * (center + perturbation i) ^ 3) =
      center ^ 3 + 3 * center * (∑ i, weight i * perturbation i ^ 2) +
        ∑ i, weight i * perturbation i ^ 3 := by
  have pointwise (i) : weight i * (center + perturbation i) ^ 3 =
      weight i * center ^ 3 + 3 * center ^ 2 * (weight i * perturbation i) +
        3 * center * (weight i * perturbation i ^ 2) + weight i * perturbation i ^ 3 := by ring
  simp only [pointwise, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, total,
    one_mul, meanZero, mul_zero, add_zero]

end QatlibQuantumCircuits.RbStats19
