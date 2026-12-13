module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Classical Fourier factors of the mid-circuit outcome record

Zhang, Chen, Liu and Jiang, arXiv:2406.02669v2, Eq. (24) and protocol step 4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MidMeasure24

open scoped BigOperators

/-- The sign weight assigned to a single measured bit for the selected frequency. -/
def outcomeSign (bit frequency : Bool) : ℝ :=
  if bit && frequency then -1 else 1

/-- Summing the two one-bit Fourier coefficients isolates the zero-outcome
component, with the common factor of two. -/
theorem binary_fourier_sum (outcome₀ outcome₁ : ℝ) :
    (outcome₀ + outcome₁) + (outcome₀ - outcome₁) = 2 * outcome₀ := by ring

/-- Taking the difference of the two one-bit Fourier coefficients isolates
the one-outcome component with the same factor of two. -/
theorem binary_fourier_difference (outcome₀ outcome₁ : ℝ) :
    (outcome₀ + outcome₁) - (outcome₀ - outcome₁) = 2 * outcome₁ := by ring

/-- The Fourier weight for two masks multiplied together is the weight at
their bitwise xor, coordinate by coordinate. -/
theorem outcome_mask_product {I : Type*} [Fintype I] (outcome a b : I → Bool) :
    (∏ i, outcomeSign (outcome i) (a i)) *
      (∏ i, outcomeSign (outcome i) (b i)) =
      ∏ i, outcomeSign (outcome i) (xor (a i) (b i)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases outcome i <;> cases a i <;> cases b i <;> simp [outcomeSign, xor]

end QatlibQuantumCircuits.MidMeasure24
