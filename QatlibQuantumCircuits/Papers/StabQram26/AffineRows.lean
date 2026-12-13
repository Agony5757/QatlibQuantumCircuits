module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Basic

/-! A row of the affine-data oracle in the computational basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.StabQram26

/-- Execute the row of CNOTs indexed by its Boolean matrix coefficients. -/
def loadRow {I : Type*} (address : I → ZMod 2) : List (Bool × I) → ZMod 2 → ZMod 2
  | [], target => target
  | (selected, i) :: rest, target =>
    loadRow address rest (if selected then target + address i else target)

/-- Evaluate the dot product of one sparse Boolean row against an address. -/
def rowValue {I : Type*} (address : I → ZMod 2) : List (Bool × I) → ZMod 2
  | [] => 0
  | (selected, i) :: rest => (if selected then address i else 0) + rowValue address rest

/-- A finite list of CNOT controls adds the corresponding binary row value to any initial
target bit. -/
theorem loadRow_action {I : Type*} (address : I → ZMod 2)
    (row : List (Bool × I)) (target : ZMod 2) :
    loadRow address row target = target + rowValue address row := by
  induction row generalizing target with
  | nil => simp [loadRow, rowValue]
  | cons entry rest ih =>
    obtain ⟨selected, i⟩ := entry
    cases selected <;> simp [loadRow, rowValue, ih, add_assoc]

/-- Adding a row offset gives the affine oracle action on an arbitrary family of target bits. -/
theorem affine_oracle_action {I J : Type*} (address : I → ZMod 2)
    (rows : J → List (Bool × I)) (offset target : J → ZMod 2) :
    (fun j => loadRow address (rows j) (target j + offset j)) =
      fun j => target j + (rowValue address (rows j) + offset j) := by
  funext j
  rw [loadRow_action, add_assoc, add_comm (offset j)]

end QatlibQuantumCircuits.StabQram26
