module

public import QatlibQuantumCircuits.Papers.ExactCT14.UnitaryDigits
public import QatlibQuantumCircuits.Papers.ExactCT14.SmallNorm

/-!
# The bottom two denominator levels

Taking both coordinates of the exact row norm proves the exclusion of exponent
one. At exponent zero the sole nonzero coefficient is a signed basis power.
These two facts require no dimension bound.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Matrix Finset
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

private theorem totals {k : ℕ} (hu : U ∈ unitaryGroup ι ℂ) (i : ι)
    {p : ι → Coeff} (hp : ∀ j, δ^k * U i j = (p j).val)
    (a b : ℤ) (h : (conj δ * δ)^k = (a:ℂ) + b*rTwo) :
    (∑ j, (p j).mass) = a ∧ (∑ j, (p j).cross) = b := by
  have e := scaled_rows hu k i i
  simp only [hp, Coeff.norm, ite_true, h, sum_add_distrib, ← sum_mul] at e
  apply quadratic_eq
  push_cast
  exact e

/-- Corollary 1 without minimality. Every unitary admitting exponent one
already admits exponent zero. -/
theorem one_implies_zero (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 1 U) : HasExp 0 U := by
  intro i j
  choose p hp using fun l => Coeff.of_mem (h i l)
  obtain ⟨hm,hc⟩ := totals hu i hp 2 1 (by simp [delta_norm])
  have ho : (∑ l, (p l).ordinary) = 2 + Real.sqrt 2 := by
    simp only [Coeff.ordinary, sum_add_distrib, ← sum_mul, ← Int.cast_sum, hm, hc]
    norm_num
  have hs : (∑ l, (p l).second) = 2 - Real.sqrt 2 := by
    simp only [Coeff.second, sum_sub_distrib, ← sum_mul, ← Int.cast_sum, hm, hc]
    norm_num
  rw [pow_zero, one_mul]
  apply Coeff.scalar_integral (p j) (by simpa only [pow_one] using hp j)
  · rw [← ho]
    apply single_le_sum _ (mem_univ j)
    intro l _
    rw [Coeff.ordinary_eq]
    exact Complex.normSq_nonneg _
  · rw [← hs]
    apply single_le_sum _ (mem_univ j)
    intro l _
    rw [Coeff.second_eq]
    exact Complex.normSq_nonneg _

theorem LeastExp.ne_one {k : ℕ} (h : LeastExp k U) (hu : U ∈ unitaryGroup ι ℂ) :
    k ≠ 1 := by
  rintro rfl
  exact Nat.not_succ_le_zero _ (h.2 _ (one_implies_zero hu h.1))

/-- Exactly one phase survives in each integral row. -/
theorem integral_row (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 0 U) (i : ι) :
    ∃ j, (∃ m < 8, U i j = ζ^m) ∧ ∀ l, l ≠ j → U i l = 0 := by
  choose p hp using fun l => Coeff.of_mem (h i l)
  obtain ⟨hm,_⟩ := totals hu i hp 1 0 (by simp)
  simp only [pow_zero, one_mul] at hp
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (hm.symm ▸ (one_ne_zero : (1:ℤ) ≠ 0) :
    ∑ j, (p j).mass ≠ 0)
  have hnon (l : ι) (_ : l ∈ univ) := (p l).mass_nonneg
  have hb := single_le_sum hnon hj
  have ho : (p j).mass = 1 := by have := (p j).mass_nonneg; omega
  refine ⟨j,?_,?_⟩
  · rw [hp]
    exact ((p j).mass_one ho).2
  · intro l hl
    rw [hp]
    apply Coeff.mass_zero
    rw [← add_sum_erase _ _ hj, ho] at hm
    have he : ∑ x ∈ univ.erase j, (p x).mass = 0 := by omega
    exact (sum_eq_zero_iff_of_nonneg (fun x _ => (p x).mass_nonneg)).mp he l
      (mem_erase.mpr ⟨hl, mem_univ _⟩)

/-- Exactly one phase survives in each integral column. -/
theorem integral_column (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 0 U) (i : ι) :
    ∃ j, (∃ m < 8, U j i = ζ^m) ∧ ∀ l, l ≠ j → U l i = 0 :=
  integral_row (transpose_mem_unitaryGroup_iff.mpr hu) h.transpose i

end QatlibQuantumCircuits.ExactCT14
