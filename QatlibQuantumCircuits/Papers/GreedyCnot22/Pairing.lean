module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.FirstPivot

/-!
# Computing a whole column of pairs in one partition traversal

Goubault de Brugière et al., arXiv:2201.06508v1, §3.2, Algorithm 2.
The recursion uses the original rows throughout. Each subtree leaves at
most one unmodified row. The parent then compares just the two survivors.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Rows" => Finset (Fin n)
local notation "Word" => List (Cnot (Fin n))
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)

/-- A list of ordered pair eliminations. The higher row leaves the
candidate set immediately and is never used in the rest of the pass. -/
inductive Pairs : Rows → Word → Rows → Prop
  | nil (s : Rows) : Pairs s [] s
  | cons {s r : Rows} {gs : Word} {g : Cnot (Fin n)}
      (lt : g.control < g.target) (hc : g.control ∈ s) (ht : g.target ∈ s)
      (tail : Pairs (s.erase g.target) gs r) : Pairs s (g :: gs) r

variable {s t r u : Finset (Fin n)} {gs ws : List (Cnot (Fin n))}

/-- Exactly one row leaves the candidate set per pair. -/
theorem Pairs.count (h : Pairs s gs r) : gs.length + r.card = s.card := by
  induction h with
  | nil => simp
  | cons _ _ ht _ ih =>
    rw [List.length_cons]
    have := card_erase_add_one ht
    omega

/-- The survivor set is a subset of the original candidates. -/
theorem Pairs.subset (h : Pairs s gs r) : r ⊆ s := by
  induction h with
  | nil => exact Subset.rfl
  | cons _ _ _ _ ih => exact ih.trans (erase_subset _ _)

/-- The minimum-index row survives every comparison involving its group. -/
theorem Pairs.keep_min (h : Pairs s gs r) {i : Fin n} (hi : i ∈ s)
    (least : ∀ j ∈ s, i ≤ j) : i ∈ r := by
  induction h with
  | nil => exact hi
  | @cons s r gs g lt hc ht tail ih =>
    exact ih (mem_erase.mpr ⟨((least _ hc).trans_lt lt).ne, hi⟩)
      (fun j hj => least j (mem_of_mem_erase hj))

private theorem Pairs.append (h : Pairs s gs r) (k : Pairs r ws t) :
    Pairs s (gs ++ ws) t := by
  induction h with
  | nil => exact k
  | cons lt hc ht _ ih => exact .cons lt hc ht (ih k)

private theorem Pairs.frame (h : Pairs s gs r) (d : Disjoint s t) :
    Pairs (s ∪ t) gs (r ∪ t) := by
  induction h with
  | nil => exact .nil _
  | @cons s r gs g lt hc ht tail ih =>
    refine .cons lt (mem_union_left _ hc) (mem_union_left _ ht) ?_
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp d ht)]
    exact ih (d.mono_left (erase_subset _ _))

private theorem Pairs.combine (a : Pairs s gs r) (b : Pairs t ws u) (d : Disjoint s t) :
    Pairs (s ∪ t) (gs ++ ws) (r ∪ u) := by
  apply (a.frame d).append
  rw [union_comm r t, union_comm r u]
  exact b.frame (d.symm.mono_right a.subset)

/-- Merge the unmodified rows of the two subtrees. With fewer than
two survivors there is no gate to append. -/
inductive Merge : Rows → Word → Rows → Prop
  | skip {s : Rows} (small : s.card ≤ 1) : Merge s [] s
  | pair {i j : Fin n} (lt : i < j) : Merge {i, j} [⟨i, j, lt.ne⟩] {i}

private theorem merge_exists (hs : s.card ≤ 2) : ∃ gs r, Merge s gs r := by
  by_cases h : s.card ≤ 1
  · exact ⟨_, _, .skip h⟩
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨_, _, .pair lt⟩
  · rw [pair_comm]
    exact ⟨_, _, .pair gt⟩

private theorem Merge.valid (h : Merge s gs r) : Pairs s gs r ∧ r.card ≤ 1 := by
  cases h with
  | skip small => exact ⟨.nil _, small⟩
  | @pair i j lt =>
    refine ⟨.cons lt (by simp) (by simp) ?_, by simp⟩
    have e : ({i, j} : Rows).erase j = {i} := by
      ext k
      simp
      grind
    change Pairs (({i, j} : Rows).erase j) [] {i}
    rw [e]
    exact .nil _

/-- A derivation of SelectAllRowOperations. Both recursive calls use
the same original matrix. The zero branch is executed first. -/
inductive SelectAll (A : Mat) : List (Fin n) → Rows → Word → Rows → Prop
  | stop {cols : List (Fin n)} {s : Rows} (small : s.card ≤ 1) :
      SelectAll A cols s [] s
  | fork {c : Fin n} {cols : List (Fin n)} {s r t u : Rows} {as bs cs : Word}
      (many : 2 ≤ s.card)
      (left : SelectAll A cols (s.filter fun i => ¬ A i c = 1) as r)
      (right : SelectAll A cols (s.filter fun i => A i c = 1) bs t)
      (join : Merge (r ∪ t) cs u) : SelectAll A (c :: cols) s (as ++ bs ++ cs) u

variable {A : Matrix (Fin n) (Fin n) (ZMod 2)} {cols : List (Fin n)}

/-- Even though all pairs are computed in advance, both endpoints are
still present when each pair is used. At most one row survives. -/
theorem SelectAll.valid (h : SelectAll A cols s gs r) : Pairs s gs r ∧ r.card ≤ 1 := by
  induction h with
  | stop small => exact ⟨.nil _, small⟩
  | @fork c cols s r t u as bs cs _ _ _ join ih0 ih1 =>
    have d := (disjoint_filter_filter_not s s (fun i => A i c = 1)).symm
    have a := ih0.1.combine ih1.1 d
    rw [union_comm, filter_union_filter_not_eq] at a
    exact ⟨a.append join.valid.1, join.valid.2⟩

/-- When the remaining columns distinguish all candidates the recursion
finishes before it could read a nonexistent column. -/
theorem select_all_exists
    (sep : ∀ i ∈ s, ∀ j ∈ s, (∀ c ∈ cols, A i c = A j c) → i = j) :
    ∃ gs r, SelectAll A cols s gs r := by
  induction cols generalizing s with
  | nil =>
    refine ⟨_, _, .stop (le_of_not_gt ?_)⟩
    intro h
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp h
    exact ne (sep i hi j hj (by simp))
  | cons c cols ih =>
    by_cases small : s.card ≤ 1
    · exact ⟨_, _, .stop small⟩
    have sub (p : Fin n → Prop) [DecidablePred p]
        (same : ∀ i, p i → ∀ j, p j → A i c = A j c) :
        ∃ gs r, SelectAll A cols (s.filter p) gs r := by
      apply ih
      intro i hi j hj eq
      obtain ⟨is, ip⟩ := mem_filter.mp hi
      obtain ⟨js, jp⟩ := mem_filter.mp hj
      apply sep i is j js
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact same i ip j jp
      · exact eq d hd
    have binary : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    obtain ⟨as, r, left⟩ := sub (fun i => ¬ A i c = 1)
      (fun _ hi _ hj => (binary _ hi).trans (binary _ hj).symm)
    obtain ⟨bs, t, right⟩ := sub (fun i => A i c = 1)
      (fun _ hi _ hj => hi.trans hj.symm)
    obtain ⟨cs, u, join⟩ := merge_exists ((card_union_le r t).trans
      (Nat.add_le_add left.valid.2 right.valid.2))
    exact ⟨_, _, .fork (by omega) left right join⟩

end QatlibQuantumCircuits.GreedyCnot22
