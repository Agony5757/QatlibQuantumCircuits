module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Moments

/-!
# Which correlations can change the mean cosine?

The cosine coefficients can only use even subsets of indices. Sine
coefficients can only use odd subsets. All sums of indices are binary.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Moments

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V]

def CanSum (A : Finset (Mask V)) (t : Mask V) (k : ℕ) :=
  ∃ U ⊆ A, U.card % 2 = k ∧ ∑ s ∈ U, s = t

omit [DecidableEq V] in
theorem skip {A : Finset (Mask V)} {s t : Mask V} {k : ℕ} (h : CanSum A t k) :
    CanSum (insert s A) t k := by
  obtain ⟨U,hu,he,ht⟩ := h
  exact ⟨U,hu.trans (subset_insert ..),he,ht⟩

omit [Fintype V] [DecidableEq V] in
theorem cancel (s t : Mask V) : s + (t+s) = t := by
  funext x
  exact (show ∀ a b : ZMod 2, a+(b+a) = b by decide) (s x) (t x)

omit [DecidableEq V] in
theorem take {A : Finset (Mask V)} {s t : Mask V} {k : ℕ} (hs : s ∉ A)
    (h : CanSum A (t+s) k) : CanSum (insert s A) t (1-k) := by
  obtain ⟨U,hu,he,ht⟩ := h
  have hn : s ∉ U := fun h => hs (hu h)
  exact ⟨insert s U,insert_subset_insert s hu,by rw [card_insert_of_notMem hn]; omega,
    by rw [sum_insert hn,ht,cancel]⟩

theorem insert_mode (a : Angles V) {s : Mask V} {A : Finset (Mask V)} (h : s ∉ A) :
    series (restrict a (insert s A)) = add (series (restrict a A)) s (a s) := by
  funext t
  rw [selected,sum_insert h,add,selected,add_comm]

theorem support (a : Angles V) (A : Finset (Mask V)) (t : Mask V) :
    (¬CanSum A t 0 → C (series (restrict a A)) t = 0) ∧
    (¬CanSum A t 1 → S (series (restrict a A)) t = 0) := by
  induction A using Finset.induction generalizing t with
  | empty =>
    have he : series (restrict a ∅) = 0 := by funext x; simp [selected]
    rw [he,c_zero,s_zero]
    exact ⟨fun h => ite_eq_right (fun e => h ⟨∅,Subset.rfl,rfl,by simp [e]⟩),fun _ => rfl⟩
  | @insert s A hs ih =>
    rw [insert_mode a hs,c_add,s_add]
    constructor
    · intro h
      rw [(ih t).1 (fun hm => h (skip hm)),(ih (t+s)).2 (fun hm => h (take hs hm))]
      simp
    · intro h
      rw [(ih t).2 (fun hm => h (skip hm)),(ih (t+s)).1 (fun hm => h (take hs hm))]
      simp

end QatlibQuantumCircuits.ApproxDiag24.Moments
