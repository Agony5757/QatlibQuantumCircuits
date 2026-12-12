module

public import Mathlib.RepresentationTheory.Invariants

/-! # The symmetrizer is a projector

Wang et al., arXiv:2511.06012v2, Proposition 4. The permutation
symmetrizer is a finite-group average of the permutation action.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpinZx26

/-- The finite-group average fixes its image and hence is an idempotent.
For tensor-factor permutations this is the symmetrizer projector. -/
theorem symmetrizer_idempotent {R G V : Type*}
    [CommRing R] [Group G] [Fintype G] [AddCommGroup V] [Module R V]
    [Invertible (Fintype.card G : R)] (action : Representation R G V) :
    action.averageMap.comp action.averageMap = action.averageMap := by
  ext v
  exact action.averageMap_id _ (action.averageMap_invariant v)

/-- A vector is fixed by the symmetrizer exactly when it is invariant
under the underlying finite-group action. -/
theorem symmetrizer_fixes_iff {R G V : Type*}
    [CommRing R] [Group G] [Fintype G] [AddCommGroup V] [Module R V]
    [Invertible (Fintype.card G : R)] (action : Representation R G V) (v : V) :
    action.averageMap v = v ↔ v ∈ action.invariants := by
  exact ⟨fun h => h ▸ action.averageMap_invariant v, action.averageMap_id v⟩

end QatlibQuantumCircuits.SpinZx26
