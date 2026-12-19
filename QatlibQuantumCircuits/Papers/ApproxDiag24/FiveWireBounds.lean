module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.FiveWireData

/-!
# Four-element subsets beyond the first two
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.FiveWire

open Finset

theorem exchange (f : I → ℕ) {A B : Finset I} (h : A.card = B.card)
    (hs : ∀ i ∈ A, i ∉ B → ∀ j ∈ B, j ∉ A → f i ≤ f j) :
    ∑ i ∈ A, f i ≤ ∑ j ∈ B, f j := by
  rw [← sum_inter_add_sum_sdiff A B f,← sum_inter_add_sum_sdiff B A f,inter_comm A B]
  apply Nat.add_le_add_left
  have hc := card_sdiff_comm h
  by_cases hm : (A \ B).Nonempty
  · obtain ⟨k,hk,hl⟩ := exists_max_image _ f hm
    calc
      _ ≤ ∑ _ ∈ A \ B, f k := sum_le_sum hl
      _ = ∑ _ ∈ B \ A, f k := by rw [sum_const,sum_const,hc]
      _ ≤ _ := sum_le_sum fun i hi =>
        hs k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2 i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  · have he := not_nonempty_iff_eq_empty.mp hm
    simp [he]

theorem top_total {A : Finset I} (hc : A.card = 4) : ∑ i ∈ A, mag i ≤ 50000 := by
  have h := high_check
  apply le_trans _ h.2.1
  apply exchange _ (hc.trans h.1.symm)
  exact fun i _ hn j hj _ => h.2.2 j hj i hn

theorem third_bound {A : Finset I} (hc : A.card = 4) (h₁ : A ≠ firstFour) (h₂ : A ≠ nextFour) :
    654750 ≤ total A := by
  by_cases h : firstThree ⊆ A
  · have hs : firstThree ⊂ A := ⟨h,fun ha => by
      have hle := card_le_card ha
      rw [hc] at hle
      exact (by decide +kernel : ¬4 ≤ firstThree.card) hle⟩
    obtain ⟨i,hi,hx⟩ := exists_of_ssubset hs
    have he : insert i firstThree = A := by
      apply eq_of_subset_of_card_le (insert_subset hi h)
      rw [hc,card_insert_of_notMem hx]
      decide +kernel
    have hn : i ∉ firstFive := by
      simp only [firstFive,firstFour,mem_insert]
      rintro (rfl|rfl|h)
      · exact h₂ he.symm
      · exact h₁ he.symm
      · exact hx h
    rw [← he]
    exact alternate_fifth _ hn
  · obtain ⟨i,hi,hn⟩ := not_subset.mp h
    obtain ⟨hm,he,hl⟩ := missing_small _ hi
    exact he.trans (exchange _ (hm.trans hc.symm)
      (fun x hx _ y hy => hl x hx y (by rintro rfl; contradiction)))

end QatlibQuantumCircuits.ApproxDiag24.FiveWire
