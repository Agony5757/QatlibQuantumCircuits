module

public import QatlibQuantumCircuits.Papers.ExactCT14.MatchedPair
public import QatlibQuantumCircuits.Papers.ExactCT14.Elementary
public import QatlibQuantumCircuits.Papers.ExactCT14.SmallNorm
import Mathlib.Tactic.LinearCombination

/-!
# Scalar and matrix tests in the normalization of the paper

The scalar hypothesis uses the actual squared norms in both embeddings.
The row tests apply the same concrete two-level matrix to all columns.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Complex
open scoped ComplexConjugate

private theorem norm_delta : normSq δ = 2 + Real.sqrt 2 := by
  apply Complex.ofReal_injective
  rw [normSq_eq_conj_mul_self,delta_norm]
  push_cast
  rfl

private theorem other_norm_delta : normSq (1-ζ) = 2 - Real.sqrt 2 := by
  apply Complex.ofReal_injective
  rw [normSq_eq_conj_mul_self,map_sub,map_one]
  push_cast
  change (1 - conj ζ) * (1-ζ) = 2 - rTwo
  rw [rTwo_as_phase]
  have h := phase_norm
  rw [conj_phase] at h ⊢
  linear_combination h

/-- Lemma 3. For a numerator p at candidate exponent one, the other
embedding sends δ to 1−ω and the two odd numerator coefficients to their
negatives. This candidate cannot be least under the two norm bounds. -/
theorem scalar_no_one {x : ℂ} {p : Coeff} (hx : δ*x = p.val)
    (h : normSq x ≤ 1) (g : normSq (p.other.val / (1 - ζ)) ≤ 1) :
    x ∈ cyclo := by
  have ne : 1 - ζ ≠ 0 := by
    intro e
    have he := (sub_eq_zero.mp e).symm
    have hf := phase_four
    rw [he] at hf
    norm_num at hf
  apply Coeff.scalar_integral p hx
  · rw [Coeff.ordinary_eq,← hx,map_mul,← norm_delta]
    exact mul_le_of_le_one_right (normSq_nonneg _) h
  · have h' := mul_le_of_le_one_left (normSq_nonneg (1 - ζ)) g
    rw [← map_mul,div_mul_cancel₀ _ ne,other_norm_delta] at h'
    rwa [Coeff.second_eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {U : Matrix ι ι ℂ}

/-- Corollary 2 with a common exponent and no minimality restriction. -/
theorem keep_rows (hu : HasExp k U) (i j : ι) (h : i ≠ j)
    (he : ∀ l, Cong 2 (δ^k * U i l) (δ^k * U j l)) :
    HasExp k ((Elem.had i j h).mat * U) := by
  intro x l
  obtain ⟨hp,hm⟩ := matched_two (he l) (hu j l)
  rw [Elem.mat_mul]
  simp only [Elem.act]
  split
  · rw [← mul_div_assoc,mul_add]; exact hp
  · split
    · rw [← mul_div_assoc,mul_sub]; exact hm
    · exact hu x l

/-- Corollary 3 on both selected rows of the same matrix, with the global
nonincrease included. Other rows need not decrease. -/
theorem lower_rows (hu : HasExp (k+1) U) (i j : ι) (h : i ≠ j)
    (he : ∀ l, Cong 3 (δ^(k+1) * U i l) (δ^(k+1) * U j l)) :
    let V := (Elem.had i j h).mat * U
    HasExp (k+1) V ∧ ∀ l, δ^k * V i l ∈ cyclo ∧ δ^k * V j l ∈ cyclo := by
  refine ⟨keep_rows hu i j h (fun l => (he l).weaken (by decide)),fun l => ?_⟩
  simp only [Elem.mat_mul,Elem.act,ite_true,ite_eq_right (Ne.symm h)]
  exact lower_pair (hu i l) (hu j l) (he l)

end QatlibQuantumCircuits.ExactCT14
