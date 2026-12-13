module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Basic

/-! # Length-limited synthesis in a Cayley graph

arXiv:1209.3275v1, definitions of Cayley graph distance and reversible gate libraries.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CayleySynth12

/-- A library word of at most the given length joins two permutations
when multiplying by its product reaches the second state. -/
def reaches {G : Type*} [Group G] (S : Set G) (n : ℕ) (u v : G) : Prop :=
  ∃ word : List G, (∀ gate ∈ word, gate ∈ S) ∧ word.length ≤ n ∧ u * word.prod = v

/-- A common left translation preserves length-limited synthesis. -/
theorem reaches_translate {G : Type*} [Group G] (S : Set G) (n : ℕ) (a u v : G) :
    reaches S n (a * u) (a * v) ↔ reaches S n u v := by
  constructor <;> rintro ⟨word, hWord, hLen, hEnd⟩
  · exact ⟨word, hWord, hLen, mul_left_cancel (a := a) (by rw [← mul_assoc]; exact hEnd)⟩
  · exact ⟨word, hWord, hLen, by rw [mul_assoc, hEnd]⟩

/-- Concatenating two implementation words costs at most the sum of
their length bounds. -/
theorem reaches_triangle {G : Type*} [Group G] {S : Set G} {m n : ℕ} {u v w : G}
    (h₁ : reaches S m u v) (h₂ : reaches S n v w) : reaches S (m + n) u w := by
  obtain ⟨a, ha, hma, hua⟩ := h₁
  obtain ⟨b, hb, hnb, hvb⟩ := h₂
  refine ⟨a ++ b, ?_, ?_, ?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (ha g) (hb g)
  · simpa using Nat.add_le_add hma hnb
  · rw [List.prod_append, ← mul_assoc, hua, hvb]

end QatlibQuantumCircuits.CayleySynth12
