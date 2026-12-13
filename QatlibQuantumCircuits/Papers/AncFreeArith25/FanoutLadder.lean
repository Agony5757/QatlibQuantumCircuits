module

public import Mathlib.Data.List.Basic

/-! The basis-label identity relating fan-out and the CNOT ladder. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.AncFreeArith25

/-- The tail labels of the CNOT ladder, keeping the preceding wire fixed. -/
def differences (previous : Bool) : List Bool → List Bool
  | [] => []
  | bit :: rest => (previous ^^ bit) :: differences bit rest

/-- The tail labels of the inverse ladder, recovering them by prefix XOR. -/
def accumulate (previous : Bool) : List Bool → List Bool
  | [] => []
  | bit :: rest =>
    let next := previous ^^ bit
    next :: accumulate next rest

private theorem accumulate_differences_xor (mask previous : Bool) (bits : List Bool) :
    accumulate (mask ^^ previous) (differences previous bits) =
      bits.map (fun bit => mask ^^ bit) := by
  induction bits generalizing previous with
  | nil => rfl
  | cons bit rest ih =>
    have h : ((mask ^^ previous) ^^ (previous ^^ bit)) = (mask ^^ bit) := by
      cases mask <;> cases previous <;> cases bit <;> rfl
    simp only [accumulate, differences, h, List.map_cons, ih bit]

/-- Prefix XOR recovers an arbitrary input tail when it starts from the original preceding
bit. -/
theorem inverse_ladder_action (previous : Bool) (bits : List Bool) :
    accumulate previous (differences previous bits) = bits := by
  simpa using accumulate_differences_xor false previous bits

/-- Initializing tail reconstruction at zero after the first ladder toggles every original
tail bit by the first control. -/
theorem fanout_via_ladders (control : Bool) (bits : List Bool) :
    accumulate false (differences control bits) = bits.map (fun bit => control ^^ bit) := by
  simpa using accumulate_differences_xor control control bits

end QatlibQuantumCircuits.AncFreeArith25
