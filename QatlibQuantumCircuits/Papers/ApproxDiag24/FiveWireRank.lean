module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.FiveWireBounds
public import QatlibQuantumCircuits.Papers.ApproxDiag24.LowerError

/-!
# Rigorous first and second place for the printed five-wire coefficients

The two winners are independent of the bijection between numeric labels
and bit masks. No claim about unreported angle digits is needed.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FiveWire

open Finset

abbrev R := Mask (Fin 5)

def angles (e : I ≃ R) (s : R) : ℝ := (raw (e.symm s) : ℝ) / 10000

def discrepancy (e : I ≃ R) (A : Finset I) := loss (angles e) (A.image e)ᶜ

variable (e : I ≃ R)

theorem magnitudes (i : I) : |angles e (e i)| = (mag i:ℝ)/10000 := by
  simp [angles,abs_div,mag]

theorem l1 {A : Finset I} (h : A.card = 4) : ∑ s ∈ A.image e, |angles e s| ≤ 5 := by
  rw [sum_image e.injective.injOn]
  simp only [magnitudes,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  have ht : (↑(∑ i ∈ A, mag i):ℝ) ≤ 50000 := by exact_mod_cast top_total h
  linarith

theorem energy_scaled (A : Finset I) :
    energy (angles e) (A.image e) = (total A : ℝ) / 100000000 := by
  rw [energy,sum_image e.injective.injOn]
  calc
    _ = ∑ i ∈ A, (mag i:ℝ)^2 / 100000000 := by
      apply sum_congr rfl
      intro i _
      rw [← sq_abs,magnitudes,div_pow]
      norm_num
    _ = _ := by simp only [total, Nat.cast_sum,Nat.cast_pow,div_eq_mul_inv,← sum_mul]

theorem upper (A : Finset I) : discrepancy e A ^ 2 ≤ (total A:ℝ) / 400000000 := by
  have h := loss_bound (angles e) (A.image e)ᶜ
  rw [compl_compl,energy_scaled] at h
  unfold discrepancy
  linarith

theorem lower {A : Finset I} (h : A.card = 4) (hc : discrepancy e A ^ 2 ≤ 1/625) :
    6/25 * ((total A:ℝ) / 100000000) ≤ discrepancy e A ^ 2 := by
  rw [← energy_scaled]
  exact four_lower _ ((card_image_of_injective _ e.injective).trans h) (l1 e h) hc

theorem first_beats_second : discrepancy e firstFour < discrepancy e nextFour := by
  have h1 := upper e firstFour
  have h2 := upper e nextFour
  rw [printed_energy.1] at h1
  rw [printed_energy.2.1] at h2
  have h3 := lower e printed_energy.2.2.2 (by norm_num at h2; linarith)
  rw [printed_energy.2.1] at h3
  norm_num at h1 h3
  by_contra! hn
  have hs := pow_le_pow_left₀ (show 0 ≤ discrepancy e nextFour from error_nonneg _ _) hn 2
  linarith

theorem second_beats_rest {A : Finset I} (h : A.card = 4)
    (h₁ : A ≠ firstFour) (h₂ : A ≠ nextFour) :
    discrepancy e nextFour < discrepancy e A := by
  have hu := upper e nextFour
  rw [printed_energy.2.1] at hu
  norm_num at hu
  by_contra! hn
  have hs := pow_le_pow_left₀ (show 0 ≤ discrepancy e A from error_nonneg _ _) hn 2
  have ht := lower e h (by linarith)
  have hc : (654750:ℝ) ≤ total A := by exact_mod_cast third_bound h h₁ h₂
  linarith

theorem ranking {A : Finset I} (h : A.card = 4) (hn : A ≠ firstFour) :
    discrepancy e firstFour < discrepancy e nextFour ∧ discrepancy e nextFour ≤ discrepancy e A := by
  refine ⟨first_beats_second e,?_⟩
  by_cases he : A = nextFour
  · exact he.symm ▸ le_rfl
  · exact (second_beats_rest e h hn he).le

end QatlibQuantumCircuits.ApproxDiag24.FiveWire
