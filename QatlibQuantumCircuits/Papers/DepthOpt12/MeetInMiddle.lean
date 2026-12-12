module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Set.Basic

/-!
# Exact depth splitting for meet-in-the-middle search

Amy, Maslov, Mosca and Roetteler, arXiv:1206.0758v3, §3, Lemma 1.
An allowed element represents a complete parallel layer; the proof applies to unitary groups.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12

variable {G : Type*} [Group G]

/-- Elements implementable by exactly `d` layers, each drawn from the allowed layer set. -/
def depthSet (layers : Set G) (d : ℕ) : Set G :=
  {U | ∃ word : List G, word.length = d ∧ (∀ g ∈ word, g ∈ layers) ∧ word.prod = U}

/-- Reversing a word and inverting each layer realizes the inverse at the same depth. -/
theorem inv_mem_depthSet {layers : Set G}
    (closed : ∀ g ∈ layers, g⁻¹ ∈ layers) {d : ℕ} {U : G}
    (hU : U ∈ depthSet layers d) : U⁻¹ ∈ depthSet layers d := by
  obtain ⟨word, hw, hmem, rfl⟩ := hU
  refine ⟨(word.map Inv.inv).reverse, by simpa, ?_, (List.prod_inv_reverse word).symm⟩
  intro g hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact closed u (hmem u hu)

/-- A circuit of depth `d + e` exists exactly when an inverse-prefix translation of the target
meets the set of suffixes of depth `e`. -/
theorem split_iff (layers : Set G) (d e : ℕ) (U : G) :
    U ∈ depthSet layers (d + e) ↔
      (∃ V ∈ depthSet layers d, ∃ W ∈ depthSet layers e, V⁻¹ * U = W) := by
  constructor
  · rintro ⟨word, hlen, hmem, rfl⟩
    refine ⟨(word.take d).prod, ⟨word.take d, ?_, ?_, rfl⟩,
      (word.drop d).prod, ⟨word.drop d, ?_, ?_, rfl⟩, ?_⟩
    · simp [hlen]
    · exact fun g hg => hmem g (List.mem_of_mem_take hg)
    · simp [hlen, Nat.add_sub_cancel_left]
    · exact fun g hg => hmem g (List.mem_of_mem_drop hg)
    · rw [← List.prod_take_mul_prod_drop word d, inv_mul_cancel_left]
  · rintro ⟨V, ⟨pre, hpre, hp, rfl⟩, W, ⟨post, hpost, hq, rfl⟩, heq⟩
    refine ⟨pre ++ post, by simp [hpre, hpost], ?_, ?_⟩
    · intro g hg
      exact (List.mem_append.mp hg).elim (hp g) (hq g)
    · simpa [List.prod_append] using (eq_inv_mul_iff_mul_eq.mp heq.symm)

/-- For an inversion-closed layer set, the balanced depth test is the intersection of the
right-translate of the smaller layer-product set and the larger layer-product set. -/
theorem balanced_iff {layers : Set G} (closed : ∀ g ∈ layers, g⁻¹ ∈ layers)
    (l : ℕ) (U : G) :
    U ∈ depthSet layers l ↔
      (((fun V => V * U) '' depthSet layers (l / 2)) ∩
        depthSet layers (l - l / 2)).Nonempty := by
  have hsum : l / 2 + (l - l / 2) = l := Nat.add_sub_of_le (Nat.div_le_self _ _)
  have hsplit := split_iff layers (l / 2) (l - l / 2) U
  rw [hsum] at hsplit
  rw [hsplit]
  constructor
  · rintro ⟨V, hV, W, hW, hVW⟩
    exact ⟨W, ⟨V⁻¹, inv_mem_depthSet closed hV, hVW⟩, hW⟩
  · rintro ⟨W, ⟨V, hV, rfl⟩, hW⟩
    exact ⟨V⁻¹, inv_mem_depthSet closed hV, V * U, hW, by simp⟩

end QatlibQuantumCircuits.DepthOpt12
