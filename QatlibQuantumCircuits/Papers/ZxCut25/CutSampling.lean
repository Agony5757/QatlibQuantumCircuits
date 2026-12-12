module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! # The scalar arithmetic of quasiprobability sampling

Schumann, Stollenwerk and Ciani, arXiv:2503.11494v4, §II, Eqs.
(2)–(4). The coefficient vector's one-norm sets the sampling scale.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxCut25

open scoped BigOperators

/-- One-norm of the finite vector of signed coefficients. -/
def cutNorm {I : Type*} [Fintype I] (weights : I → ℝ) : ℝ :=
  ∑ i, |weights i|

/-- When the cut norm is nonzero, the absolute-weight sampling
probabilities sum to one. -/
theorem probabilities_sum_to_one {I : Type*} [Fintype I]
    (weights : I → ℝ) (nonzero : cutNorm weights ≠ 0) :
    (∑ i, |weights i| / cutNorm weights) = 1 := by
  rw [← Finset.sum_div]
  exact div_self nonzero

/-- The expectation of the reweighted sample equals the target signed
linear combination of conditional means. -/
theorem expectation_eq_signed_sum {I : Type*} [Fintype I]
    (weights observed : I → ℝ) (nonzero : cutNorm weights ≠ 0) :
    (∑ i, (|weights i| / cutNorm weights) *
      (cutNorm weights * (Real.sign (weights i) * observed i))) =
      ∑ i, weights i * observed i := by
  apply Finset.sum_congr rfl
  intro i _
  have h : |weights i| * Real.sign (weights i) = weights i := by
    rcases lt_trichotomy (weights i) 0 with negative | zero | positive
    · simp [Real.sign_of_neg negative, abs_of_neg negative]
    · simp [zero]
    · simp [Real.sign_of_pos positive, abs_of_pos positive]
  rw [← mul_assoc, div_mul_cancel₀ _ nonzero, ← mul_assoc, h]

/-- The one-norm of an independent pair of coefficient vectors is
the product of their individual one-norms. -/
theorem independent_cut_norm {I J : Type*} [Fintype I] [Fintype J]
    (left : I → ℝ) (right : J → ℝ) :
    cutNorm (fun p : I × J => left p.1 * right p.2) = cutNorm left * cutNorm right := by
  simp only [cutNorm, abs_mul, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

end QatlibQuantumCircuits.ZxCut25
