module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.EvenRelation
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Largest
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A sufficient condition for exact ranking by magnitude
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset Real

theorem larger_product {α : Type*} [DecidableEq α] {f : α → ℝ} {S T : Finset α}
    (hf : ∀ i, 0 ≤ f i) (he : S.card = T.card) (h : ∀ i ∈ S, ∀ j ∉ S, f j ≤ f i) :
    ∏ j ∈ T, f j ≤ ∏ i ∈ S, f i := by
  rw [← prod_inter_mul_prod_sdiff T S f,← prod_inter_mul_prod_sdiff S T f,inter_comm T S]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => hf i))
  have hc := card_sdiff_comm he
  by_cases hu : (T \ S).Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image _ f hu
    calc
      _ ≤ ∏ _ ∈ T \ S, f j := prod_le_prod₀ (fun i _ => hf i) hmax
      _ = ∏ _ ∈ S \ T, f j := by rw [prod_const,prod_const,hc]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hf j)
        (fun i hi => h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2)
  · have h0 := not_nonempty_iff_eq_empty.mp hu
    have h1 := card_eq_zero.mp (hc.trans (by simp [h0]))
    simp [h1,h0]

variable {V : Type*} [Fintype V] [DecidableEq V] {a : Angles V} {S T : Finset (Mask V)}

theorem valid_ranking (ha : ∀ s, |a s| ≤ π/2) (h : Largest a S)
    (hc : T.card = S.card) (hs : NoEven Sᶜ) (ht : NoEven Tᶜ) : loss a S ≤ loss a T := by
  have hn : ∀ s, 0 ≤ cos (a s) :=
    fun s => cos_nonneg_of_mem_Icc (abs_le.mp (ha s))
  have he : Sᶜ.card = Tᶜ.card := by rw [card_compl,card_compl,hc]
  have hm : ∀ i ∈ Sᶜ, ∀ j ∉ Sᶜ, cos (a j) ≤ cos (a i) := by
    intro i hi j hj
    simp only [mem_compl,not_not] at hi hj
    rw [← cos_abs,← cos_abs (a i)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ((ha j).trans (by linarith [pi_pos]))
      (h j hj i hi)
  have hsq : loss a S ^ 2 ≤ loss a T ^ 2 := by
    rw [product_error a S hs,product_error a T ht]
    linarith [larger_product hn he hm]
  exact le_of_sq_le_sq hsq (error_nonneg _ _)

theorem three_ranking (ha : ∀ s, |a s| ≤ π/2) (h : Largest a S) (hc : T.card = S.card)
    (hn : Sᶜ.card ≤ 3) : loss a S ≤ loss a T := by
  have he : Tᶜ.card = Sᶜ.card := by rw [card_compl,card_compl,hc]
  exact valid_ranking ha h hc (up_to_three hn) (up_to_three (he.le.trans hn))

end QatlibQuantumCircuits.ApproxDiag24
