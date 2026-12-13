module

public import QatlibQuantumCircuits.Papers.MbqcCla09.CarryNetworks
public import Mathlib.Data.List.Basic

/-! Block and merge phases of the windowed carry-lookahead recurrence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.WindowCarry25

open MbqcCla09

/-- Carry summary of a block given in increasing bit significance. -/
def summarize : List (Bool × Bool) → Carry
  | [] => ⟨false, true⟩
  | (a, b) :: high => (summarize high).combine (Carry.bit a b)

/-- For arbitrary finite Boolean input columns, applying the computed generate–propagate
summary equals the serial carry fold. -/
theorem summary_apply (columns : List (Bool × Bool)) (incoming : Bool) :
    (summarize columns).apply incoming =
      columns.foldl (fun c (a, b) => (Carry.bit a b).apply c) incoming := by
  induction columns generalizing incoming with
  | nil => simp [summarize, Carry.apply]
  | cons bits high ih =>
    obtain ⟨a, b⟩ := bits
    simp only [summarize, apply_combine, List.foldl_cons, ih]

private theorem summarize_exclusive (columns : List (Bool × Bool)) :
    ((summarize columns).gen && (summarize columns).prop) = false := by
  induction columns with
  | nil => rfl
  | cons bits high ih =>
    obtain ⟨a, b⟩ := bits
    apply combine_exclusive _ _ ih
    cases a <;> cases b <;> rfl

/-- The inter-block carry, masked by the local propagator, is XORed into the local generator. -/
theorem merge_phase (low within : List (Bool × Bool)) :
    ((summarize (low ++ within)).apply false) =
      Bool.xor (summarize within).gen
        ((summarize within).prop && (summarize low).apply false) := by
  rw [summary_apply, List.foldl_append, ← summary_apply, ← summary_apply]
  exact (xor_forms (summarize within) (summarize low)
    ((summarize low).apply false) (summarize_exclusive within)).1

end QatlibQuantumCircuits.WindowCarry25
