module

public import Mathlib.Data.Nat.Basic

/-! # Segment-tree sibling-pair memory intervals

arXiv:2510.16149v2, Proposition 3 and §5.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TreePrepare25

/-- The memory location of a sibling pair at zero-based level height. -/
def address (height slot : ℕ) : ℕ := 2 ^ height + slot

/-- Exactly the valid slots lie in the contiguous interval assigned to
their level, from the power of two to the next power of two. -/
theorem address_range (height slot : ℕ) :
    slot < 2 ^ height ↔
      2 ^ height ≤ address height slot ∧ address height slot < 2 ^ (height + 1) := by
  rw [Nat.pow_succ]
  unfold address
  omega

/-- A valid location at one level precedes all locations at the next level. -/
theorem lower_level_before (height slot nextSlot : ℕ) (h : slot < 2 ^ height) :
    address height slot < address (height + 1) nextSlot := by
  exact Nat.lt_of_lt_of_le ((address_range height slot).1 h).2 (Nat.le_add_right _ _)

end QatlibQuantumCircuits.TreePrepare25
