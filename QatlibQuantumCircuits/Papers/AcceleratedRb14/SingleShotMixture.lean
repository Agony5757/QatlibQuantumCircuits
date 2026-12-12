module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Marginal likelihood and variance of a randomized single-shot trial

Granade, Ferrie and Cory, arXiv:1404.5275v2, Appendix A, Eqs. (A3)–(A7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.AcceleratedRb14

open scoped BigOperators

/-- Mixing sequence-conditioned Bernoulli trials yields a Bernoulli law
whose parameter is the mean of the individual probabilities. -/
theorem failure_marginal {I : Type*} [Fintype I] (weight probability : I → ℝ)
    (total : ∑ i, weight i = 1) :
    (∑ i, weight i * (1 - probability i)) = 1 - ∑ i, weight i * probability i := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, total]

/-- The marginal Bernoulli variance is the sum of the between-sequence
variance and the averaged within-sequence variances. -/
theorem single_shot_total_variance {I : Type*} [Fintype I] (weight probability : I → ℝ)
    (total : ∑ i, weight i = 1) :
    (∑ i, weight i * probability i) * (1 - ∑ i, weight i * probability i) =
      (∑ i, weight i * (probability i - ∑ j, weight j * probability j) ^ 2) +
        ∑ i, weight i * probability i * (1 - probability i) := by
  let mean := ∑ i, weight i * probability i
  change mean * (1 - mean) =
    (∑ i, weight i * (probability i - mean) ^ 2) + ∑ i, weight i * probability i * (1 - probability i)
  rw [← Finset.sum_add_distrib]
  have perTrial (i) : weight i * (probability i - mean) ^ 2 +
      weight i * probability i * (1 - probability i) =
        (1 - 2 * mean) * (weight i * probability i) + weight i * mean ^ 2 := by ring
  simp only [perTrial, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul]
  change mean * (1 - mean) = (1 - 2 * mean) * mean + mean ^ 2
  ring

/-- Conditioning on a second finite observation cancels the normalization
constant of the first update in the two-step posterior. -/
theorem two_observations_posterior (prior first second z₁ z₂ : ℝ)
    (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    ((prior * first / z₁) * second) / (z₂ / z₁) = (prior * first * second) / z₂ := by
  field_simp

end QatlibQuantumCircuits.AcceleratedRb14
