module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Bool.Basic

/-! # Interleaved operands in the two-dimensional nearest-neighbor adder

arXiv:1008.5093v1, §2.1 and Fig. 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GridAdder10

/-- Zero-based column and bit slot for a square column layout. -/
def coordinates (height index : ℕ) : ℕ × ℕ := (index / height, index % height)

/-- Each bit slot uses two consecutive rows, one for each input operand. -/
def physicalRow (height index : ℕ) (secondOperand : Bool) : ℕ :=
  2 * (coordinates height index).2 + secondOperand.toNat

/-- The operand rows for every bit pair are adjacent. -/
theorem paired_rows (height index : ℕ) :
    physicalRow height index true = physicalRow height index false + 1 := by
  simp [physicalRow]

/-- From the column and physical row one can recover the input bit
index as well as the operand selector. -/
theorem decode_row (height index : ℕ) (secondOperand : Bool) :
    height * (coordinates height index).1 + physicalRow height index secondOperand / 2 = index ∧
      physicalRow height index secondOperand % 2 = secondOperand.toNat := by
  simp only [physicalRow, coordinates]
  have hmod := Nat.mod_add_div index height
  cases secondOperand <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

end QatlibQuantumCircuits.GridAdder10
