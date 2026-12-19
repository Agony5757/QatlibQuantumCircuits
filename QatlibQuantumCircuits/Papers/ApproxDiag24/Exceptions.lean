module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Grid

/-!
# The exceptional quarter for normalized diagonal error
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Grid

open Finset

variable {ι : Type*} [Fintype ι]

def bad (ε : ℝ) (a b : ι → ℂ) := univ.filter (fun i => 2*ε < ‖a i-b i‖/2)

theorem good {ε : ℝ} {a b : ι → ℂ} {i : ι} (h : i ∉ bad ε a b) :
    ‖a i - b i‖/2 ≤ 2*ε := by simpa [bad] using h

theorem exceptional {ε : ℝ} (he : 0 < ε) {a b : ι → ℂ} (h : error a b ≤ ε) :
    (bad ε a b).card ≤ Fintype.card ι / 4 := by
  cases isEmpty_or_nonempty ι with
  | inl hi => simp [bad]
  | inr hi =>
    have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hq := pow_le_pow_left₀ (error_nonneg a b) h 2
    rw [sq_error,meanSq,div_le_iff₀ hn] at hq
    have ht : (bad ε a b).card * (2*ε)^2 ≤ ε^2 * (Fintype.card ι : ℝ) := by
      calc
        _ = ∑ _ ∈ bad ε a b, (2*ε)^2 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ bad ε a b, (‖a i-b i‖/2)^2 :=
          sum_le_sum (fun _ hi => pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.le _)
        _ ≤ diagonalErrorSq a b :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := hq
    have hc : (bad ε a b).card * 4 ≤ Fintype.card ι := by
      have : ((bad ε a b).card:ℝ)*4 ≤ (Fintype.card ι:ℝ) :=
        (mul_le_mul_iff_left₀ (show 0 < ε^2 by positivity)).mp (by nlinarith)
      exact_mod_cast this
    omega

abbrev Small (ι : Type*) [Fintype ι] :=
  {s : Finset ι // s.card ≤ Fintype.card ι / 4}

abbrev ExceptionList (ι : Type*) [Fintype ι] (q : ℕ) :=
  Σ s : Small ι, ↥s.val → Fin q

variable [DecidableEq ι]

theorem exception_count (q : ℕ) (hq : 0 < q) :
    Fintype.card (ExceptionList ι q) ≤ 2^Fintype.card ι * q^(Fintype.card ι/4) := by
  have hc : Fintype.card (Small ι) ≤ 2^Fintype.card ι :=
    (Fintype.card_subtype_le _).trans_eq Fintype.card_finset
  rw [Fintype.card_sigma]
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  calc
    _ ≤ ∑ _ : Small ι, q^(Fintype.card ι/4) := by
      apply sum_le_sum
      intro s _
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact Nat.pow_le_pow_right hq s.property
    _ = _ := by simp

end QatlibQuantumCircuits.ApproxDiag24.Grid
