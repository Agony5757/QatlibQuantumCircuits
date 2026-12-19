module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Weight
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Largest

/-!
# A well-defined ranked cutoff, including ties
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset

variable {α : Type*} [Fintype α]

def Cut (v : α → ℝ) (k : ℕ) (c : ℝ) :=
  (univ.filter (fun i => c < v i)).card < k ∧ k ≤ (univ.filter (fun i => c ≤ v i)).card

def magnitude (a : α → ℝ) (m : ℝ) (i : α) := |a i| / m

theorem cutoff {a : α → ℝ} {k : ℕ} {m : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : k ≤ Fintype.card α) :
    ∃ c, Cut (magnitude a m) k c := by
  classical
  obtain ⟨S,he,hs⟩ := largest_exists a hl
  have hn : S.Nonempty := card_pos.mp (he.symm ▸ hk)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (magnitude a m) hn
  refine ⟨magnitude a m j,?_,?_⟩
  · rw [← he]
    apply card_lt_card
    constructor
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      by_contra ha
      exact (hs j hj i ha).not_gt ((scale hm _ _).mp hi')
    · exact fun h => (mem_filter.mp (h hj)).2.false
  · rw [← he]
    exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,hmin i hi⟩)

theorem cutoff_range {v : α → ℝ} {k : ℕ} {c : ℝ} (h : Cut v k c) : 0 < k ∧ k ≤ Fintype.card α :=
  ⟨(Nat.zero_le _).trans_lt h.1,h.2.trans (card_le_univ _)⟩

theorem too_large (v : α → ℝ) {C : ℕ} (h : Fintype.card α < C+2) :
    ¬ ∃ c, Cut v (C+2) c := fun ⟨_,hc⟩ => h.not_ge (cutoff_range hc).2

theorem active_cap {v : α → ℝ} {k : ℕ} {γ c : ℝ} (h : Cut v k c) (hg : 0 < γ) :
    (univ.filter (fun i => 1/2 < logistic γ c (v i))).card < k := by
  simp only [threshold hg]
  exact h.1

theorem all_tied (c : ℝ) (γ : ℝ) :
    (univ.filter (fun _ : α => 1/2 < logistic γ c c)).card = 0 := by simp

end QatlibQuantumCircuits.ApproxDiag24
