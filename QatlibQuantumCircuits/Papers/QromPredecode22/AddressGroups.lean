module

public import Mathlib.Data.Bool.Basic

/-! # Factoring an address match through two predecoders

arXiv:2204.03097v1, §3.2, address pre-decoding.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QromPredecode22

/-- The match condition used to activate a data load. -/
noncomputable def addressMatch {I : Type*} (input pattern : I → Bool) : Bool := by
  classical
  exact decide (∀ i, input i = pattern i)

/-- Independent high and low address addressMatch combine to the exact
original condition for any two index sets. -/
theorem matches_split {I J : Type*} (input pattern : Sum I J → Bool) :
    addressMatch input pattern =
      (addressMatch (input ∘ Sum.inl) (pattern ∘ Sum.inl) &&
        addressMatch (input ∘ Sum.inr) (pattern ∘ Sum.inr)) := by
  classical
  unfold addressMatch
  rw [← Bool.decide_and]
  apply Bool.decide_congr
  constructor
  · intro h
    exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨left, right⟩ (i | j)
    · exact left i
    · exact right j

/-- With a mismatched high group the combined control cannot trigger. -/
theorem mismatched_high_disables {I J : Type*} (input pattern : Sum I J → Bool)
    (h : addressMatch (input ∘ Sum.inl) (pattern ∘ Sum.inl) = false) :
    addressMatch input pattern = false := by
  rw [matches_split, h]
  rfl

end QatlibQuantumCircuits.QromPredecode22
