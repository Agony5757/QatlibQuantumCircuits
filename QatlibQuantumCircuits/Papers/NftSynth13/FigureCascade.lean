module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Bool.Basic

/-! The circuit and the printed truth table of the three-wire example in Fig. 4. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.NftSynth13

def encode (a b c : Bool) : Fin 8 :=
  ⟨4 * a.toNat + 2 * b.toNat + c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

/-- Eq. (3) applied to the six gates in the displayed order from left to right. -/
def cascade (a b c : Bool) : Fin 8 :=
  let c := c ^^ (a && b)
  let c := c ^^ b
  let b := !b
  let b := b ^^ (a && c)
  let c := c ^^ a
  encode (a ^^ c) b c

/-- Computing the listed gates in displayed left-to-right order yields the full revised truth
table. -/
theorem cascade_table :
    [cascade false false false, cascade false false true, cascade false true false,
      cascade false true true, cascade true false false, cascade true false true,
      cascade true true false, cascade true true true] = [2, 7, 5, 0, 3, 4, 1, 6] := by
  decide

/-- Fig. 4b reports output six in the second row, while Fig. 4a sends that input to seven. -/
theorem second_row_discrepancy : cascade false false true = 7 ∧ cascade false false true ≠ 6 := by
  decide

end QatlibQuantumCircuits.NftSynth13
