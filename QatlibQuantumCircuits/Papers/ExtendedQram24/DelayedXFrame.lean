module

public import Mathlib.Data.Bool.Basic

/-! # Delaying an X correction across a controlled routing swap

arXiv:2412.10318v2, §IV, in situ delayed twirling.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExtendedQram24

/-- A logical routing operation swaps the two data wires when enabled. -/
def route (control : Bool) (data : Bool × Bool) : Bool × Bool :=
  if control then (data.2, data.1) else data

/-- Apply a pending X on the selected wire, keeping the other data bit. -/
def flipAt (right : Bool) (data : Bool × Bool) : Bool × Bool :=
  if right then (data.1, !data.2) else (!data.1, data.2)

/-- A pending bit flip follows the logical destination wire when moved
from the input to the output side of a controlled swap. -/
theorem route_x_frame (control source : Bool) (data : Bool × Bool) :
    route control (flipAt source data) =
      flipAt (Bool.xor source control) (route control data) := by
  cases control <;> cases source <;> rfl

/-- Applying the carried frame at the destination recovers the ideal routing. -/
theorem delayed_frame_cancels (control source : Bool) (data : Bool × Bool) :
    flipAt (Bool.xor source control) (route control (flipAt source data)) =
      route control data := by
  rw [route_x_frame]
  rcases data with ⟨a, b⟩
  cases control <;> cases source <;> cases a <;> cases b <;> rfl

end QatlibQuantumCircuits.ExtendedQram24
