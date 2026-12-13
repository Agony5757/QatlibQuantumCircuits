module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic

/-! Support growth for a finite sequence of batched database updates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.Compressed20

/-- For arbitrary finite old and new supports, when all new entries lie in the old support or
the queried addresses the cardinal grows by no more than the queried count. -/
theorem update_support_bound {A : Type*} [DecidableEq A] (before after touched : Finset A)
    (h : ∀ a ∈ after, a ∈ touched ∨ a ∈ before) :
    after.card ≤ before.card + touched.card := by
  have hsubset : after ⊆ before ∪ touched := by
    intro a ha
    exact Finset.mem_union.mpr (h a ha).symm
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le before touched)

/-- Accumulate the set of possible nonempty entries after the supplied update batches. -/
def possibleSupport {A : Type*} [DecidableEq A] (initial : Finset A)
    (batches : List (Finset A)) : Finset A :=
  batches.foldl (fun previous touched => previous ∪ touched) initial

/-- Iterating a finite list of bounded query sets adds at most the per-batch cap times the
number of rounds to the old support. -/
theorem batched_support_bound {A : Type*} [DecidableEq A] (initial : Finset A)
    (batches : List (Finset A)) (width : ℕ) (h : ∀ touched ∈ batches, touched.card ≤ width) :
    (possibleSupport initial batches).card ≤ initial.card + batches.length * width := by
  induction batches generalizing initial with
  | nil => simp [possibleSupport]
  | cons touched rest ih =>
    have htouch := h touched List.mem_cons_self
    have hrest : ∀ r ∈ rest, (r : Finset A).card ≤ width :=
      fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hs := ih (initial ∪ touched) hrest
    have hu := Finset.card_union_le initial touched
    simp only [possibleSupport, List.foldl_cons] at hs ⊢
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end QatlibQuantumCircuits.Compressed20
