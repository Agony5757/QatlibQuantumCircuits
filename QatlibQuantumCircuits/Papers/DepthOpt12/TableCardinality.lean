module

public import QatlibQuantumCircuits.Papers.DepthOpt12.BoundedSearch
public import Mathlib.Data.Finset.Card

/-!
# Counting distinct unitaries in an exact-depth table

Amy et al., arXiv:1206.0758v3, §3, p. 6. The cardinality bound applies
to the set of products even when many different words have the same action.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12

variable {G : Type*} [Group G]

omit [Group G] in
private theorem count_extensions (letters : List G) (ws : List (List G)) :
    (letters.flatMap fun g => ws.map (g :: ·)).length = letters.length * ws.length := by
  induction letters with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- Count ordered words before identifying equal products, including the depth-zero word. -/
theorem word_count (layers : List G) (d : ℕ) :
    (words layers d).length = layers.length ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words, count_extensions, ih, pow_succ, Nat.mul_comm]

/-- There is a finite table representing exactly the depth-d products of the given
parallel layers, and its cardinality is at most the d-th power of the alphabet size. -/
theorem table_cardinality (V : Finset G) (d : ℕ) :
    ∃ S : Finset G, (∀ U, U ∈ S ↔ U ∈ depthSet (↑V : Set G) d) ∧ S.card ≤ V.card ^ d := by
  classical
  let entries := (words V.toList d).map List.prod
  refine ⟨entries.toFinset, ?_, ?_⟩
  · intro U
    have he : allowed V.toList = (↑V : Set G) := by ext; simp [allowed]
    rw [← he, depth_iff_word]
    simp only [entries, List.mem_toFinset, List.mem_map]
  · exact entries.toFinset_card_le.trans (by simp [entries, word_count])

end QatlibQuantumCircuits.DepthOpt12
