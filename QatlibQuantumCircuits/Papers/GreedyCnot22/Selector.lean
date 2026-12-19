module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.RowElimination
public import Mathlib.Data.Finset.Sort

/-!
# The column scan in GreedyGE

Goubault de Brugière et al., arXiv:2201.06508v1, §3.1, Algorithm 1.
Each split keeps the one class when it contains a pair and the zero class
otherwise. At the first disagreement between the two selected rows, no
third row can share their preceding prefix.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open Finset

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)

/-- The unit lower triangular invariant throughout the row operations. -/
structure Lower (A : Mat) : Prop where
  /-- There are no entries above the diagonal. -/
  upper : ∀ i j, i < j → A i j = 0
  /-- All pivots are one. -/
  diag : ∀ i, A i i = 1

/-- Retain the preferred class at the current column. -/
def splitRows (A : Mat) (c : Fin n) (s : Finset (Fin n)) : Finset (Fin n) :=
  let ones := s.filter fun i => A i c = 1
  if 2 ≤ ones.card then ones else s.filter fun i => ¬ A i c = 1

/-- Stop at two rows, scanning columns from the supplied list. -/
def scan (A : Mat) : List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], s => s
  | c :: cs, s => if s.card ≤ 2 then s else scan A cs (splitRows A c s)

/-- Algorithm 1 starts with every row and scans in increasing wire order. -/
def selected (A : Mat) : Finset (Fin n) := scan A univ.sort univ

variable {A : Matrix (Fin n) (Fin n) (ZMod 2)} {s : Finset (Fin n)} {cs : List (Fin n)} {c i j : Fin n}

/-- A unit lower triangular matrix has distinct rows even when viewed just
as functions with no linear-algebra structure. -/
theorem Lower.injective (ht : Lower A) : Function.Injective fun i => A i := by
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (zero_ne_one ((ht.upper i j lt).symm.trans
      ((congrFun h j).trans (ht.diag j)))).elim
  · exact eq
  · exact (zero_ne_one ((ht.upper j i gt).symm.trans
      ((congrFun h.symm i).trans (ht.diag i)))).elim

private theorem split_subset (A : Mat) (c : Fin n) (s : Finset (Fin n)) :
    splitRows A c s ⊆ s := by
  unfold splitRows
  dsimp only
  split <;> exact filter_subset _ _

private theorem split_two (A : Mat) (c : Fin n) (h : 2 < s.card) :
    2 ≤ (splitRows A c s).card := by
  have e := card_filter_add_card_filter_not (s := s) (fun i => A i c = 1)
  simp only [splitRows]
  split <;> omega

private theorem split_agree (hi : i ∈ splitRows A c s) (hj : j ∈ splitRows A c s) :
    A i c = A j c := by
  have binary : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  simp only [splitRows] at hi hj
  split at hi
  · rename_i h
    rw [ite_eq_left h] at hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  · rename_i h
    rw [ite_eq_right h] at hj
    exact (binary _ (mem_filter.mp hi).2).trans (binary _ (mem_filter.mp hj).2).symm

private theorem same_split {r : Fin n} (hi : i ∈ splitRows A c s)
    (hr : r ∈ s) (he : A r c = A i c) : r ∈ splitRows A c s := by
  simp only [splitRows] at hi ⊢
  split <;> rename_i h
  · rw [ite_eq_left h] at hi
    exact mem_filter.mpr ⟨hr, he.trans (mem_filter.mp hi).2⟩
  · rw [ite_eq_right h] at hi
    exact mem_filter.mpr ⟨hr, fun e => (mem_filter.mp hi).2 (he.symm.trans e)⟩

/-- Every returned row was in the initial candidate set. -/
theorem scan_subset (A : Mat) (cs : List (Fin n)) (s : Finset (Fin n)) :
    scan A cs s ⊆ s := by
  induction cs generalizing s with
  | nil => exact Subset.rfl
  | cons c cs ih =>
    rw [scan]
    split
    · exact Subset.rfl
    · exact (ih _).trans (split_subset _ _ _)

private theorem scan_size (hs : 2 ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, (∀ c ∈ cs, A i c = A j c) → i = j) :
    (scan A cs s).card = 2 := by
  induction cs generalizing s with
  | nil =>
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp hs
    exact (ne (sep i hi j hj (by simp))).elim
  | cons c cs ih =>
    rw [scan]
    split
    · exact le_antisymm (by assumption) hs
    · rename_i h
      apply ih (split_two _ _ (lt_of_not_ge h))
      intro i hi j hj eq
      apply sep i (split_subset _ _ _ hi) j (split_subset _ _ _ hj)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact split_agree hi hj
      · exact eq d hd

/-- The scan always returns a pair for a triangular operator of width at least two. -/
theorem selected_card (ht : Lower A) (hn : 2 ≤ n) : (selected A).card = 2 := by
  apply scan_size (by simpa using hn)
  intro i _ j _ h
  exact ht.injective (funext fun c => h c (by simp))

private theorem only_pair {r : Fin n} (hs : s.card ≤ 2) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) (hr : r ∈ s) : r = i ∨ r = j := by
  have sub : ({i, j} : Finset _) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have e := eq_of_subset_of_card_le sub (by simpa [ne] using hs)
  simpa using (show r ∈ ({i, j} : Finset _) by rw [e]; exact hr)

private theorem scan_prefix (sorted : cs.Pairwise (· ≤ ·))
    (hi : i ∈ scan A cs s) (hj : j ∈ scan A cs s) (ne : i ≠ j)
    {d : Fin n} (hd : d ∈ cs) (diff : A i d ≠ A j d)
    {r : Fin n} (hr : r ∈ s) (same : ∀ t < d, A r t = A i t) :
    r = i ∨ r = j := by
  induction cs generalizing s with
  | nil => simp at hd
  | cons c cs ih =>
    rw [scan] at hi hj
    by_cases h : s.card ≤ 2
    · rw [ite_eq_left h] at hi hj
      exact only_pair h hi hj ne hr
    rw [ite_eq_right h] at hi hj
    have hi' := scan_subset _ _ _ hi
    have hj' := scan_subset _ _ _ hj
    have cd : c ≠ d := fun he => diff (he ▸ split_agree hi' hj')
    have hd' := (List.mem_cons.mp hd).resolve_left cd.symm
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp sorted
    exact ih tail hi hj hd' (same_split hi' hr (same c (lt_of_le_of_ne (le d hd') cd)))

/-- If the selected pair differs at a column, the entire common prefix up
to the first such column singles out that pair. This is the prefix property
used to bound operations that do not clear a whole block. -/
theorem selected_prefix (hi : i ∈ selected A) (hj : j ∈ selected A) (ne : i ≠ j)
    {d : Fin n} (diff : A i d ≠ A j d) (r : Fin n)
    (same : ∀ t < d, A r t = A i t) : r = i ∨ r = j :=
  scan_prefix (univ.pairwise_sort (· ≤ ·)) hi hj ne (by simp) diff (mem_univ _) same

end QatlibQuantumCircuits.GreedyCnot22
