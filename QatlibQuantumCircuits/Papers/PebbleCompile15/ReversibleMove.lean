module

public import Mathlib.Data.Finset.Basic

/-! # Placement and cleanup of a reversible pebble step

arXiv:1510.00377v1, reversible pebble games and dependency graphs.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PebbleCompile15

/-- A reversible step toggles the live value for one dependency node. -/
def toggle {V : Type*} [DecidableEq V] (node : V) (live : Finset V) : Finset V :=
  if node ∈ live then live.erase node else insert node live

/-- Toggling leaves all other live-node indicators unchanged. -/
theorem other_live {V : Type*} [DecidableEq V] (node other : V) (live : Finset V)
    (h : other ≠ node) : other ∈ toggle node live ↔ other ∈ live := by
  unfold toggle
  split <;> simp [h]

/-- A step can be undone whenever its prerequisites exclude the toggled
node, since all prerequisite indicators are preserved. -/
theorem legal_reverse {V : Type*} [DecidableEq V] (pre live : Finset V) (node : V)
    (noSelf : node ∉ pre) :
    pre ⊆ toggle node live ↔ pre ⊆ live := by
  constructor <;> intro h v hv
  · exact (other_live node v live (fun e => noSelf (e ▸ hv))).1 (h hv)
  · exact (other_live node v live (fun e => noSelf (e ▸ hv))).2 (h hv)

/-- Reversing the move restores the exact original live set. -/
theorem toggle_twice {V : Type*} [DecidableEq V] (node : V) (live : Finset V) :
    toggle node (toggle node live) = live := by
  by_cases h : node ∈ live
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

end QatlibQuantumCircuits.PebbleCompile15
