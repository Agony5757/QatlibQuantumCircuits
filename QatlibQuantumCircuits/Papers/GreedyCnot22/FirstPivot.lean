module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Selector

/-!
# The leftmost unfinished column

Goubault de Brugière et al., arXiv:2201.06508v1, §3.1. At a unit
column the one class has size at most one. The two witnesses of the
first unfinished column survive every earlier split.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A : Matrix (Fin n) (Fin n) (ZMod 2)} {q : Fin n} {g : Cnot (Fin n)}

/-- In the first unfinished column there is a subdiagonal one and
every earlier column is already reduced. -/
structure First (A : Mat) (q : Fin n) : Prop where
  /-- All entries below earlier pivots vanish. -/
  before : ∀ c < q, ∀ i, c < i → A i c = 0
  /-- A real elimination is still needed in this column. -/
  live : ∃ j, q < j ∧ A j q = 1

/-- A nonterminal triangular matrix has a first column to work on. -/
theorem first_exists (ht : Lower A) (hna : A ≠ 1) : ∃ q, First A q := by
  let bad := univ.filter fun c => ∃ j, c < j ∧ A j c = 1
  have nonempty : bad.Nonempty := by
    by_contra none
    apply hna
    ext i j
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (ht.upper i j lt).trans (Matrix.one_apply_ne lt.ne).symm
    · subst j
      simp [ht.diag]
    · rw [Matrix.one_apply_ne gt.ne.symm]
      have hn : A i j ≠ 1 :=
        fun e => none ⟨j, mem_filter.mpr ⟨mem_univ _, i, gt, e⟩⟩
      exact (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ hn
  let q := bad.min' nonempty
  refine ⟨q, ?_, (mem_filter.mp (bad.min'_mem nonempty)).2⟩
  intro c hc i hi
  have hn : A i c ≠ 1 := fun e => (not_le_of_gt hc)
    (bad.min'_le c (mem_filter.mpr ⟨mem_univ _, i, hi, e⟩))
  exact (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ hn

/-- Both selected rows have a one in the earliest unfinished column. -/
theorem First.chosen (first : First A q) (ht : Lower A) :
    ∀ i ∈ selected A, A i q = 1 := by
  obtain ⟨j, qj, hj⟩ := first.live
  suffices ∀ (cs : List (Fin n)) (s : Finset (Fin n)), cs.Pairwise (· ≤ ·) →
      q ∈ cs → q ∈ s → j ∈ s → ∀ i ∈ scan A cs s, A i q = 1 from
    this _ _ (univ.pairwise_sort _) (by simp) (mem_univ _) (mem_univ _)
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro s sorted qin qs js i hi
    rw [scan] at hi
    by_cases small : s.card ≤ 2
    · rw [ite_eq_left small] at hi
      have sub : ({q, j} : Finset _) ⊆ s := insert_subset qs (singleton_subset_iff.mpr js)
      have e := eq_of_subset_of_card_le sub (by simpa [qj.ne] using small)
      rw [← e, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ht.diag _
      · exact hj
    rw [ite_eq_right small] at hi
    by_cases cq : c = q
    · subst c
      have two : 2 ≤ (s.filter fun r => A r q = 1).card :=
        one_lt_card.mpr ⟨q, mem_filter.mpr ⟨qs, ht.diag q⟩,
          j, mem_filter.mpr ⟨js, hj⟩, qj.ne⟩
      have chosen := scan_subset _ _ _ hi
      simp only [splitRows, ite_eq_left two] at chosen
      exact (mem_filter.mp chosen).2
    · have qmem := (List.mem_cons.mp qin).resolve_left (Ne.symm cq)
      obtain ⟨le, rest⟩ := List.pairwise_cons.mp sorted
      have lt := lt_of_le_of_ne (le q qmem) cq
      have one : (s.filter fun r => A r c = 1) ⊆ {c} := by
        intro r hr
        have e := (mem_filter.mp hr).2
        rw [mem_singleton]
        rcases lt_trichotomy r c with l | eq | g
        · exact (zero_ne_one ((ht.upper r c l).symm.trans e)).elim
        · exact eq
        · exact (zero_ne_one ((first.before c lt r g).symm.trans e)).elim
      have few : ¬2 ≤ (s.filter fun r => A r c = 1).card := by
        have h := card_le_card one
        rw [card_singleton] at h
        omega
      apply ih (splitRows A c s) rest qmem _ _ i hi
      · simp [splitRows, few, qs, first.before c lt q lt]
      · simp [splitRows, few, js, first.before c lt j (lt.trans qj)]

/-- A step of Algorithm 1, with the pivot recorded for counting. -/
structure Step (A : Mat) (q : Fin n) (g : Cnot (Fin n)) : Prop where
  /-- Input matrix invariant. -/
  lower : Lower A
  /-- Leftmost column that requires elimination. -/
  first : First A q
  /-- Ordered pair as in Algorithm 1. -/
  ordered : g.control < g.target
  /-- The actual output of the column scan is used. -/
  pair : selected A = {g.control, g.target}

/-- Every nonidentity state admits a legal next step of the printed selector. -/
theorem step_exists (ht : Lower A) (hna : A ≠ 1) : ∃ q g, Step A q g := by
  obtain ⟨q, hq⟩ := first_exists ht hna
  obtain ⟨j, lt, _⟩ := hq.live
  have hn : 2 ≤ n := by omega
  obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp (selected_card ht hn)
  rcases lt_or_gt_of_ne ne with ab | ba
  · exact ⟨q, ⟨a, b, ne⟩, ht, hq, ab, eq⟩
  · exact ⟨q, ⟨b, a, ne.symm⟩, ht, hq, ba, eq.trans (pair_comm a b)⟩

/-- Both endpoints carry the pivot and the target lies strictly below it. -/
theorem Step.pivot (h : Step A q g) :
    A g.control q = 1 ∧ A g.target q = 1 ∧ q ≤ g.control ∧ q < g.target := by
  have hc := h.first.chosen h.lower g.control (by simp [h.pair])
  have ht := h.first.chosen h.lower g.target (by simp [h.pair])
  have le : q ≤ g.control := le_of_not_gt fun lt =>
    zero_ne_one ((h.lower.upper _ _ lt).symm.trans hc)
  exact ⟨hc, ht, le, le.trans_lt h.ordered⟩

/-- Reuse the elementary elimination lemma to propagate triangularity. -/
theorem Step.next_lower (h : Step A q g) : Lower (g.parity * A) := by
  obtain ⟨a, b, _⟩ := greedy_step A h.ordered h.lower.upper h.lower.diag
  exact ⟨a, b⟩

/-- All target entries through the current pivot are now zero. -/
theorem Step.clears (h : Step A q g) (c : Fin n) (hc : c ≤ q) :
    (g.parity * A) g.target c = 0 := by
  apply (greedy_step A h.ordered h.lower.upper h.lower.diag).2.2
  rcases hc.eq_or_lt with rfl | lt
  · exact h.pivot.1.trans h.pivot.2.1.symm
  · exact (h.first.before c lt _ (lt.trans_le h.pivot.2.2.1)).trans
      (h.first.before c lt _ (lt.trans h.pivot.2.2.2)).symm

end QatlibQuantumCircuits.GreedyCnot22
