module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! # Rank-one comparison of decay and gate-set fidelity

Qi and Ng, arXiv:1805.10622v2, §5, Eqs. (17)–(19).
-/

@[expose] public section

namespace QatlibQuantumCircuits.InfidelityRb18

/-- The normalized fidelity factor in the two-coordinate reduction. -/
noncomputable def fidelityFactor (β s x y : ℝ) : ℝ := x * (β * x + s * y)

/-- A unit overlap pair and a projected unit vector give the upper
Rayleigh bound on the normalized fidelity factor. -/
theorem fidelity_upper (β s x y : ℝ) (hβ : 0 ≤ β)
    (hunit : s ^ 2 = 1 - β ^ 2) (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    fidelityFactor β s x y ≤ (1 + β) / 2 := by
  have hIdentity : (1 + β) * ((1 + β) * (x ^ 2 + y ^ 2) -
      2 * fidelityFactor β s x y) = ((1 + β) * y - s * x) ^ 2 := by
    unfold fidelityFactor
    linear_combination -x ^ 2 * hunit
  have hdiff : 0 ≤ (1 + β) * ((1 + β) * (x ^ 2 + y ^ 2) -
      2 * fidelityFactor β s x y) := hIdentity.symm ▸ sq_nonneg _
  have hl : 0 < 1 + β := by positivity
  have hsum := nonneg_of_mul_nonneg_right hdiff hl
  have hbound := mul_le_mul_of_nonneg_left hxy hl.le
  linarith

/-- Keeping the same normalized decay rate can allow fidelity factors
strictly above and strictly below it in the two-coordinate model. -/
theorem opposite_comparisons :
    fidelityFactor (3 / 5) (4 / 5) 0 1 < 3 / 5 ∧
      3 / 5 < fidelityFactor (3 / 5) (4 / 5) (4 / 5) (3 / 5) := by
  norm_num [fidelityFactor]

end QatlibQuantumCircuits.InfidelityRb18
