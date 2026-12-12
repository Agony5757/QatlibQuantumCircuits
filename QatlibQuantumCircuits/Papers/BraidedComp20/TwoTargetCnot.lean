module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # Logical two-target interaction in a braided CNOT

Hanks, Estarellas, Munro and Nemoto, arXiv:1912.11503v2, Figure 2(d–e).
-/

@[expose] public section

namespace QatlibQuantumCircuits.BraidedComp20

open BinaryCircuit
open scoped Matrix

/-- The simultaneous Boolean label action of two distinct targets of a common control. -/
def twoTarget {V : Type*} [DecidableEq V] (control first second : V) (x : V → ZMod 2) :
    V → ZMod 2 :=
  fun w => if w = first ∨ w = second then x w + x control else x w

/-- Executing the two ordinary CNOTs toggles each target by the original control label. -/
theorem two_target_action {V : Type*} [Fintype V] [DecidableEq V]
    (g h : Cnot V) (same : g.control = h.control) (distinct : g.target ≠ h.target)
    (x : V → ZMod 2) :
    (h.parity * g.parity) *ᵥ x = twoTarget g.control g.target h.target x := by
  rw [← Matrix.mulVec_mulVec, g.parity_mulVec, h.parity_mulVec, ← same]
  funext w
  by_cases a : w = g.target
  · subst w
    simp [twoTarget, distinct]
  · by_cases b : w = h.target
    · subst w
      have controlDifferent : h.control ≠ g.target := same ▸ g.distinct
      simp [twoTarget, distinct.symm, same, controlDifferent]
    · simp [twoTarget, a, b]

/-- The order of the two target gates does not change the two-target action. -/
theorem two_target_commute {V : Type*} [Fintype V] [DecidableEq V]
    (g h : Cnot V) (same : g.control = h.control) (distinct : g.target ≠ h.target) :
    h.parity * g.parity = g.parity * h.parity := by
  apply Matrix.mulVec_injective
  funext x
  rw [two_target_action g h same distinct, two_target_action h g same.symm distinct.symm]
  funext w
  simp only [twoTarget, same, or_comm]

end QatlibQuantumCircuits.BraidedComp20
