module

import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.NumericSampling
import Mathlib.NumberTheory.SumFourSquares

/- Qatlib rounds both real coordinates down.
   The estimate 2/2^k is weaker than √2/2^k. Only first-quadrant
   inputs give an immediate contraction under componentwise floor. -/

open QatlibQuantumCircuits
open Qatlib.Concepts.ProbabilityCore.Concentration

private theorem floor_bounds (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (⌊(2:ℝ)^k * x⌋ : ℝ) / 2^k ∧ (⌊(2:ℝ)^k * x⌋ : ℝ) / 2^k ≤ x := by
  have ha : 0 ≤ ⌊(2:ℝ)^k * x⌋ := Int.floor_nonneg.mpr (by positivity)
  refine ⟨div_nonneg (by exact_mod_cast ha) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^k), mul_comm x]
  exact Int.floor_le _

example (z β : ℂ) (k : ℕ) (hz : ‖z‖ = 1) (hr : 0 ≤ z.re) (hi : 0 ≤ z.im)
    (hb : ‖β‖ ≤ 1) :
    let γ := dyadicRoundComplex k z
    ‖β * (z - γ)‖ ^ 2 + ‖β‖ ^ 2 * (1 - ‖γ‖ ^ 2) ≤
      (2 / (2 : ℝ)^k)^2 + 2 * (2 / (2 : ℝ)^k) := by
  have hc : ‖dyadicRoundComplex k z‖ ≤ 1 := by
    have hsq : ‖dyadicRoundComplex k z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      obtain ⟨h₁,h₂⟩ := floor_bounds _ hr k
      obtain ⟨h₃,h₄⟩ := floor_bounds _ hi k
      simpa only [dyadicRoundComplex, dyadicDecode, dyadicEncode,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add] using
        add_le_add (mul_self_le_mul_self h₁ h₂) (mul_self_le_mul_self h₃ h₄)
    rw [hz] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  exact AncillaCT12.controlled_error hz hc hb
    (by rw [norm_sub_rev]; exact dyadic_complex_error k z)

-- A separate arithmetic input for the preparation problem. The budget
-- precondition still needs to be derived for the selected integer pair.
example (m n k : ℕ) (h : m^2 + n^2 ≤ 4^k) :
    ∃ a b c d : ℕ, m^2 + n^2 + (a^2 + b^2 + c^2 + d^2) = 4^k := by
  obtain ⟨a,b,c,d,h₀⟩ := Nat.sum_four_squares (4^k - (m^2+n^2))
  exact ⟨a,b,c,d, by rw [h₀, Nat.add_sub_of_le h]⟩
