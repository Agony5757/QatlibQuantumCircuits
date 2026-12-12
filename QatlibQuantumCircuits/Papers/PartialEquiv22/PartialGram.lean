module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Star.Pi
import Mathlib.Tactic.NormNum

/-! # The Gram form of a partially observed circuit

Chen, Jiang and Hsieh, arXiv:2208.07564v1, Theorem 1 and its proof.
For each measured outcome, the remaining output amplitudes form one
rectangular block of the initialized circuit.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PartialEquiv22

open Matrix
open scoped BigOperators

/-- The probability of a measured outcome is the sum of squared
amplitudes over the unobserved output basis. -/
def outcomeProbability {X Y : Type*} [Fintype X] [Fintype Y]
    (block : Matrix Y X ℂ) (state : X → ℂ) : ℝ :=
  ∑ y, Complex.normSq ((block *ᵥ state) y)

/-- The outcome probability equals the quadratic form of the
corresponding Gram matrix. -/
theorem probability_eq_gram {X Y : Type*} [Fintype X] [Fintype Y]
    (block : Matrix Y X ℂ) (state : X → ℂ) :
    (outcomeProbability block state : ℂ) = star state ⬝ᵥ ((blockᴴ * block) *ᵥ state) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [outcomeProbability, Complex.ofReal_sum, dotProduct, Pi.star_apply,
    Complex.normSq_eq_conj_mul_self]
  rfl

/-- Equal Gram matrices give the same probability for every input,
even when the unobserved output index sets have different sizes. -/
theorem equal_grams_equal_probability {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (first : Matrix Y X ℂ) (second : Matrix Z X ℂ)
    (gram : firstᴴ * first = secondᴴ * second) (state : X → ℂ) :
    outcomeProbability first state = outcomeProbability second state := by
  have h := (probability_eq_gram first state).trans
    (gram.symm ▸ (probability_eq_gram second state).symm)
  exact_mod_cast h

private theorem matrix_eq_zero_of_quadratic {X : Type*} [Fintype X]
    (matrix : Matrix X X ℂ)
    (zeroQuad : ∀ x : X → ℂ, star x ⬝ᵥ (matrix *ᵥ x) = 0) : matrix = 0 := by
  classical
  have mixed (x y : X → ℂ) : star x ⬝ᵥ (matrix *ᵥ y) = 0 := by
    have symmetric : star x ⬝ᵥ (matrix *ᵥ y) + star y ⬝ᵥ (matrix *ᵥ x) = 0 := by
      rw [add_comm]
      simpa only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, zeroQuad x, zeroQuad y,
        zero_add, add_zero] using zeroQuad (x + y)
    have alternating : Complex.I * (star x ⬝ᵥ (matrix *ᵥ y)) -
        Complex.I * (star y ⬝ᵥ (matrix *ᵥ x)) = 0 := by
      rw [sub_eq_add_neg, add_comm]
      have expanded := zeroQuad (x + Complex.I • y)
      simpa only [star_add, star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_add,
        add_dotProduct, dotProduct_add, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, zeroQuad x, zeroQuad y, zero_add, add_zero, mul_zero, neg_mul]
        using expanded
    have same := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp alternating)
    rw [← same, ← two_mul] at symmetric
    exact (mul_eq_zero.mp symmetric).resolve_left (by norm_num)
  ext i j
  let e (k : X) : X → ℂ := Pi.single k 1
  have fixed : star (e i) = e i := by
    funext k
    by_cases same : k = i <;> simp [e, same]
  have h := mixed (e i) (e j)
  rw [fixed] at h
  simpa [e, Matrix.mulVec_single_one] using h

/-- If the probabilities agree for every input vector, the outcome
Gram matrices agree. The proof polarizes the quadratic form. -/
theorem equal_probability_iff_grams {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (first : Matrix Y X ℂ) (second : Matrix Z X ℂ) :
    (∀ state, outcomeProbability first state = outcomeProbability second state) ↔
      firstᴴ * first = secondᴴ * second := by
  constructor
  · intro same
    apply sub_eq_zero.mp
    apply matrix_eq_zero_of_quadratic
    intro state
    rw [Matrix.sub_mulVec, dotProduct_sub]
    exact sub_eq_zero.mpr ((probability_eq_gram first state).symm.trans
      ((congrArg Complex.ofReal (same state)).trans (probability_eq_gram second state)))
  · intro h state
    exact equal_grams_equal_probability first second h state

end QatlibQuantumCircuits.PartialEquiv22
