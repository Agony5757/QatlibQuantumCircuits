module

public import Mathlib.Data.Nat.Basic

/-! # Virtual QRAM page and offset coordinates

Xu and collaborators, arXiv:2306.03242v2, §3.1.3 and Fig. 4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.VirtualQram23

/-- Split an index into its page and its position within the page. -/
def splitAddress (pageSize i : ℕ) : ℕ × ℕ := (i / pageSize, i % pageSize)

/-- Concatenating the page and the offset always reconstructs the original index. -/
theorem split_recovers_address (pageSize i : ℕ) :
    pageSize * (splitAddress pageSize i).1 + (splitAddress pageSize i).2 = i := by
  simpa [splitAddress, Nat.add_comm] using Nat.mod_add_div i pageSize

/-- A valid offset and a selected page decode to exactly the chosen pair. -/
theorem decode_page_offset (pageSize page offset : ℕ) (hOffset : offset < pageSize) :
    splitAddress pageSize (pageSize * page + offset) = (page, offset) := by
  have hp : 0 < pageSize := Nat.zero_lt_of_lt hOffset
  simp only [splitAddress, Prod.mk.injEq]
  constructor
  · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hOffset, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hOffset]

end QatlibQuantumCircuits.VirtualQram23
