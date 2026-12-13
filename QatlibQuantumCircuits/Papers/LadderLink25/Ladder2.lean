module

public import Mathlib.Data.List.Basic

/-! Boolean basis action of the reversible Toffoli ladder. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.LadderLink25

/-- The simultaneous output labels of the descending Toffoli schedule. A pair is an
    untouched control and the next affected wire, in ascending wire order. -/
def ladder (previous : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | (control, target) :: rest =>
    (control, target ^^ (previous && control)) :: ladder target rest

/-- The ascending schedule reads each restored target as its next control wire. -/
def restore (previous : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | (control, target) :: rest =>
    let restored := target ^^ (previous && control)
    (control, restored) :: restore restored rest

/-- Ascending restoration of affected wires undoes the descending schedule for arbitrary
length and Boolean labels. -/
theorem restore_ladder (previous : Bool) (wires : List (Bool × Bool)) :
    restore previous (ladder previous wires) = wires := by
  induction wires generalizing previous with
  | nil => rfl
  | cons wire rest ih =>
    obtain ⟨control, target⟩ := wire
    cases previous <;> cases control <;> cases target <;> simp [ladder, restore, ih]

/-- Descending basis updates also undo the ascending schedule for arbitrary inputs. -/
theorem ladder_restore (previous : Bool) (wires : List (Bool × Bool)) :
    ladder previous (restore previous wires) = wires := by
  induction wires generalizing previous with
  | nil => rfl
  | cons wire rest ih =>
    obtain ⟨control, target⟩ := wire
    cases previous <;> cases control <;> cases target <;> simp [ladder, restore, ih]

end QatlibQuantumCircuits.LadderLink25
