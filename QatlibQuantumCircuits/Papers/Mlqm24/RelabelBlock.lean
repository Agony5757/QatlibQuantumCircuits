module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.List.Basic

/-! Reindexing a block of ordered two-wire interactions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.Mlqm24

/-- Replace each wire label in the block by its local index. -/
def relabel {A B : Type*} (index : A ≃ B) (gates : List (A × A)) : List (B × B) :=
  gates.map (fun wires => (index wires.1, index wires.2))

/-- Applying the inverse bijection restores every ordered gate pair in an arbitrary block. -/
theorem restore_block {A B : Type*} (index : A ≃ B) (gates : List (A × A)) :
    relabel index.symm (relabel index gates) = gates := by
  induction gates with
  | nil => rfl
  | cons pair gates ih =>
    simp only [relabel, List.map_cons] at ih ⊢
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ih]

/-- Wire sharing of two gates is invariant under the bijection of used labels. -/
theorem reindex_shared_wire {A B : Type*} (index : A ≃ B) (a b c d : A) :
    (index a = index c ∨ index a = index d ∨ index b = index c ∨ index b = index d) ↔
      a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [Equiv.apply_eq_iff_eq]

end QatlibQuantumCircuits.Mlqm24
