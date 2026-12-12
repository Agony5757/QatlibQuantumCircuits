module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Computing and undoing the prefix parity encoding

McDowall-Rose, Shaikh and Yeh, arXiv:2505.06212v1, §4.2 and
Proposition 2. The output bits are prefixes of the occupation word.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FermionZx25

open scoped BigOperators

/-- The parity of all occupation bits strictly before the supplied index. -/
def prefixParity (occupation : ℕ → ZMod 2) (index : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range index, occupation i

/-- The next prefix parity adds the current occupation bit. -/
theorem parity_step (occupation : ℕ → ZMod 2) (index : ℕ) :
    prefixParity occupation (index + 1) = prefixParity occupation index + occupation index :=
  Finset.sum_range_succ _ _

/-- Consecutive prefix parities add to the original occupation bit. -/
theorem parity_decodes (occupation : ℕ → ZMod 2) (index : ℕ) :
    prefixParity occupation (index + 1) + prefixParity occupation index = occupation index := by
  rw [parity_step, add_comm _ (occupation index), add_assoc, ← two_mul]
  have z : (2 : ZMod 2) = 0 := by decide
  rw [z, zero_mul, add_zero]

end QatlibQuantumCircuits.FermionZx25
