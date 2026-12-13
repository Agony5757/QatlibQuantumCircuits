module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Finset.Basic

/-! # Guarded address flips and flag cleanup

arXiv:2411.15612v1, §V B, Figs. 6–8.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FaultyTowers24

/-- The bit-flip pattern selected by a reusable flag qubit. -/
def flipMasked {I : Type*} (mask : I → Bool) (flag : Bool) (input : I → Bool) : I → Bool :=
  fun k => Bool.xor (input k) (flag && mask k)

/-- A flagged address flip does not alter the predicate used to compute
the flag if every tested bit is outside the flip mask. -/
theorem guard_invariant {I : Type*} (tested : Finset I) (mask input expected : I → Bool)
    (flag : Bool) (disjoint : ∀ k ∈ tested, mask k = false) :
    (∀ k ∈ tested, flipMasked mask flag input k = expected k) ↔
      (∀ k ∈ tested, input k = expected k) := by
  constructor <;> intro h k hk <;> simpa [flipMasked, disjoint k hk] using h k hk

/-- A bit flag computed from a guard can be uncomputed on the
new address whose guard value is still the same. -/
theorem flag_cleanup {I : Type*} (tested : Finset I) (mask input expected : I → Bool)
    (disjoint : ∀ k ∈ tested, mask k = false) :
    let flag := decide (∀ k ∈ tested, input k = expected k)
    let changed := flipMasked mask flag input
    Bool.xor flag (decide (∀ k ∈ tested, changed k = expected k)) = false := by
  dsimp
  rw [Bool.decide_congr (guard_invariant tested mask input expected _ disjoint)]
  exact Bool.xor_self _

end QatlibQuantumCircuits.FaultyTowers24
