module

public import Mathlib.Algebra.Module.Submodule.Basic
public import QatlibQuantumCircuits.Papers.GraphicalCss23.CssOrthogonality

/-! # Pure CSS states from a binary subspace

Kissinger, arXiv:2204.14038v1, §5, Theorem 5.1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PhaseFreeCss22

open GraphicalCss23
open scoped Matrix

/-- The unnormalized uniform amplitude function supported on a binary subspace. -/
noncomputable def subspaceState {V : Type*} (S : Submodule (ZMod 2) (V → ZMod 2)) :
    (V → ZMod 2) → ℂ := by
  classical
  exact fun x => if x ∈ S then 1 else 0

/-- A shift fixes the subspace state exactly when the shift lies in that subspace. -/
theorem shift_fixes_state_iff {V : Type*} (S : Submodule (ZMod 2) (V → ZMod 2))
    (a : V → ZMod 2) : xAction a (subspaceState S) = subspaceState S ↔ a ∈ S := by
  classical
  constructor
  · intro h
    by_contra ha
    have value := congrFun h 0
    simp [xAction, subspaceState, ha] at value
  · intro ha
    funext x
    have equiv : x + a ∈ S ↔ x ∈ S := by
      constructor
      · intro h
        simpa using S.sub_mem h ha
      · intro h
        exact S.add_mem h ha
    simp [xAction, subspaceState, equiv]

/-- A phase parity fixes the state exactly when its support is orthogonal to the whole
subspace over the binary field. -/
theorem phase_fixes_state_iff {V : Type*} [Fintype V] (S : Submodule (ZMod 2) (V → ZMod 2))
    (b : V → ZMod 2) :
    zAction b (subspaceState S) = subspaceState S ↔ ∀ a ∈ S, b ⬝ᵥ a = 0 := by
  classical
  constructor
  · intro h a ha
    have value := congrFun h a
    by_contra hn
    norm_num [zAction, subspaceState, ha, paritySign, hn] at value
  · intro h
    funext a
    by_cases ha : a ∈ S
    · simp [zAction, subspaceState, ha, paritySign, h a ha]
    · simp [zAction, subspaceState, ha]

end QatlibQuantumCircuits.PhaseFreeCss22
