module

public import Mathlib.GroupTheory.Perm.Basic

/-! # A three-cycle as a pair of transpositions

arXiv:1004.4320v2, §3.1, single three-cycle building block.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CycleSynth10

/-- The intended orientation of the three distinguished labels. -/
def cycle {I : Type*} [DecidableEq I] (a b c : I) (x : I) : I :=
  if x = a then b else if x = b then c else if x = c then a else x

/-- Two transpositions give the exact oriented cycle and leave
every other label fixed. -/
theorem cycle_decomposition {I : Type*} [DecidableEq I] (a b c x : I)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) x = cycle a b c x := by
  change Equiv.swap a b (Equiv.swap b c x) = _
  by_cases ha : x = a
  · subst x
    simp [cycle, Equiv.swap_apply_def, hab, hac]
  by_cases hb : x = b
  · subst x
    simp [cycle, Equiv.swap_apply_def, hac.symm, hbc.symm, hab.symm]
  by_cases hc : x = c
  · subst x
    simp [cycle, hac.symm, hbc.symm]
  · simp [cycle, Equiv.swap_apply_def, ha, hb, hc]

end QatlibQuantumCircuits.CycleSynth10
