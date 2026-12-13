module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.GroupTheory.Perm.Support

/-! # XOR restoration for independently run disjoint subcircuits

arXiv:1208.5425v1, output restoring block and Theorem 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthSynth12

/-- XOR all outputs of a parallel block on one register wire. -/
def restore : List Bool → Bool := List.foldr Bool.xor false

/-- Inactive registers holding the common input cancel in pairs, leaving
the active output on the result wire. -/
theorem inactive_pairs_cancel (pairs : ℕ) (input active : Bool) :
    restore (List.replicate (2 * pairs) input ++ [active]) = active := by
  induction pairs with
  | zero => cases active <;> rfl
  | succ pairs ih =>
    rw [show 2 * (pairs + 1) = (2 * pairs + 1) + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, restore, List.foldr_cons] at *
    rw [← Bool.xor_assoc, Bool.xor_self]
    simpa using ih

/-- Independent permutation pieces may run in either order when their
supports are disjoint. -/
theorem disjoint_order {I : Type*} (f g : Equiv.Perm I)
    (h : Equiv.Perm.Disjoint f g) (x : I) :
    f (g x) = g (f x) :=
  congrArg (fun k : Equiv.Perm I => k x) h.commute.eq

end QatlibQuantumCircuits.DepthSynth12
