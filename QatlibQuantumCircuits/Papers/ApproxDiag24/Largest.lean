module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Omitted

/-!
# What the largest magnitudes optimize

For a fixed cardinality this rule minimizes the omitted energy, and
therefore the quadratic certificate. Ties require no predetermined order.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset

variable {α : Type*} [DecidableEq α]

def Largest (a : α → ℝ) (S : Finset α) :=
  ∀ i ∈ S, ∀ j ∉ S, |a j| ≤ |a i|

theorem larger_sum {f : α → ℝ} {S T : Finset α} (he : S.card = T.card)
    (h : ∀ i ∈ S, ∀ j ∉ S, f j ≤ f i) :
    ∑ j ∈ T, f j ≤ ∑ i ∈ S, f i := by
  rw [← sum_inter_add_sum_sdiff T S f,← sum_inter_add_sum_sdiff S T f,inter_comm T S]
  apply add_le_add_right
  have hc := card_sdiff_comm he
  by_cases hu : (T \ S).Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image _ f hu
    calc
      _ ≤ ∑ _ ∈ T \ S, f j := sum_le_sum hmax
      _ = ∑ _ ∈ S \ T, f j := by rw [sum_const,sum_const,hc]
      _ ≤ _ := sum_le_sum (fun i hi => h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2)
  · have h0 := not_nonempty_iff_eq_empty.mp hu
    have h1 := card_eq_zero.mp (hc.trans (by simp [h0]))
    simp [h1,h0]

theorem largest_iff {a : α → ℝ} {S : Finset α} :
    Largest a S ↔ ∀ T : Finset α, T.card = S.card →
      ∑ j ∈ T, a j ^ 2 ≤ ∑ i ∈ S, a i ^ 2 := by
  constructor
  · exact fun h _ he => larger_sum he.symm (fun i hi j hj => sq_le_sq.mpr (h i hi j hj))
  · intro h i hi j hj
    have hj' : j ∉ S.erase i := by simp [hj]
    have he : (insert j (S.erase i)).card = S.card := by
      rw [card_insert_of_notMem hj',card_erase_add_one hi]
    have hx := h _ he
    rw [sum_insert hj',sum_erase_eq_sub hi] at hx
    apply sq_le_sq.mp
    linarith

theorem largest_exists [Fintype α] (a : α → ℝ) {k : ℕ} (hk : k ≤ Fintype.card α) :
    ∃ S : Finset α, S.card = k ∧ Largest a S := by
  have hn : (powersetCard k (univ : Finset α)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨S,hS,hs⟩ := exists_max_image _ (fun T => ∑ i ∈ T, (a i)^2) hn
  have he := (mem_powersetCard.mp hS).2
  exact ⟨S,he,largest_iff.mpr fun T ht =>
    hs T (mem_powersetCard.mpr ⟨subset_univ _,ht.trans he⟩)⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem best_energy {a : Angles V} {S T : Finset (Mask V)} (h : Largest a S)
    (he : T.card = S.card) : energy a Sᶜ ≤ energy a Tᶜ := by
  have hx := largest_iff.mp h T he
  unfold energy
  linarith [sum_add_sum_compl S (fun i => a i ^ 2),sum_add_sum_compl T (fun i => a i ^ 2)]

theorem guaranteed {a : Angles V} {S T : Finset (Mask V)} (h : Largest a S)
    (he : T.card = S.card) : loss a S ^ 2 ≤ energy a Tᶜ / 4 :=
  (loss_bound a S).trans (div_le_div_of_nonneg_right (best_energy h he) (by norm_num))

end QatlibQuantumCircuits.ApproxDiag24
