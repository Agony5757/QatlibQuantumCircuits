module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite one-hot scheduling and blocked-interaction constraints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.Muqut19

/-- Among any finite set of levels with at most one active bit, any two active candidates in
the same cycle coincide. -/
theorem one_activation_per_cycle {L : Type*} (levels : Finset L) (active : L → Bool)
    (h : (levels.filter fun i => active i = true).card ≤ 1)
    (i j : L) (hi : i ∈ levels) (hj : j ∈ levels) (hai : active i = true) (haj : active j = true) :
    i = j :=
  Finset.card_le_one_iff.mp h (Finset.mem_filter.mpr ⟨hi, hai⟩) (Finset.mem_filter.mpr ⟨hj, haj⟩)

/-- The binary inequality used for compatibility rules out an activation when the
blocked-interaction indicator is one. -/
theorem blocked_not_active (active blocked : Bool)
    (h : active.toNat + blocked.toNat ≤ 1) (hb : blocked = true) : active = false := by
  subst blocked
  cases active <;> simp_all

end QatlibQuantumCircuits.Muqut19
