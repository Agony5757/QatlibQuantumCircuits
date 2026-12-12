module

public import Mathlib.Data.Int.Basic

/-! # Two-segment connection of aligned topological assembly pins

Paler, Devitt and Fowler, arXiv:1604.08621v1, Distillation Scheduler
and Connecting Pins. This is the endpoint geometry before obstacle checks.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TopoAssem16

/-- A pin on the three-coordinate lattice. -/
structure Pin where
  /-- Coordinate along the stacking axis. -/
  i : ℤ
  /-- Coordinate shared by pins in the aligned schedule. -/
  j : ℤ
  /-- Coordinate on the time axis. -/
  t : ℤ

/-- Endpoints with a common j coordinate can be joined via a pin that matches
the first endpoint along j and t, and the second along i and j. -/
theorem aligned_two_segments (a b : Pin) (aligned : a.j = b.j) :
    ∃ corner : Pin,
      a.j = corner.j ∧ a.t = corner.t ∧ corner.i = b.i ∧ corner.j = b.j := by
  exact ⟨⟨b.i, a.j, a.t⟩, rfl, rfl, rfl, aligned⟩

end QatlibQuantumCircuits.TopoAssem16
