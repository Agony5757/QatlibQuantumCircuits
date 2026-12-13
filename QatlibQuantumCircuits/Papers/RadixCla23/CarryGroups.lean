module

public import QatlibQuantumCircuits.Papers.MbqcCla09.CarryNetworks

/-! # Higher radix grouping of carry lookahead

arXiv:2304.02921v2, §3.2, Eqs. (4)–(7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RadixCla23

open MbqcCla09

/-- Summarize blocks in descending significance order. -/
def summarize : List Carry → Carry := List.foldr Carry.combine ⟨false, true⟩

/-- The local generate-propagate network agrees with two concatenated runs. -/
theorem summarize_append (high low : List Carry) :
    summarize (high ++ low) = (summarize high).combine (summarize low) := by
  induction high with
  | nil =>
    simp only [List.nil_append]
    rcases summarize low with ⟨g, p⟩
    cases g <;> cases p <;> rfl
  | cons block rest ih =>
    change block.combine (summarize (rest ++ low)) =
      (block.combine (summarize rest)).combine (summarize low)
    rw [ih, carry_assoc]

/-- Grouping an arbitrary word into higher radix blocks preserves the
same generate-propagate pair as the flattened bit list. -/
theorem summarize_groups (blocks : List (List Carry)) :
    summarize blocks.flatten = summarize (blocks.map summarize) := by
  induction blocks with
  | nil => rfl
  | cons high rest ih =>
    change summarize (high ++ rest.flatten) =
      (summarize high).combine (summarize (rest.map summarize))
    rw [summarize_append, ih]

end QatlibQuantumCircuits.RadixCla23
