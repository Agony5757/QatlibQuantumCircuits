module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Local complementation is involutive

Duncan, Kissinger, Perdrix and van de Wetering, arXiv:1902.03178v6,
Definitions 4.1 and 4.3. The graph operation toggles edges between distinct
neighbors and preserves incidence at the center.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphZx20

/-- Toggle the adjacency of each pair of distinct neighbors of the center. -/
noncomputable def localComplement {V : Type*} (graph : SimpleGraph V) (center : V) :
    SimpleGraph V := by
  classical
  exact {
    Adj := fun v w =>
      if graph.Adj center v ∧ graph.Adj center w ∧ v ≠ w then ¬ graph.Adj v w
      else graph.Adj v w
    symm := by
      constructor
      intro v w adjacent
      have same : (graph.Adj center w ∧ graph.Adj center v ∧ w ≠ v) ↔
          (graph.Adj center v ∧ graph.Adj center w ∧ v ≠ w) := by
        simp [and_left_comm, ne_comm]
      rw [if_congr same rfl rfl]
      rw [graph.adj_comm w v]
      exact adjacent
    loopless := by
      constructor
      intro v
      simp }

/-- Local complementation preserves all adjacencies at its center. -/
@[simp] theorem adj_center {V : Type*} (graph : SimpleGraph V) (center v : V) :
    (localComplement graph center).Adj center v ↔ graph.Adj center v := by
  classical
  simp [localComplement]

/-- Complementing at the same center twice restores the original graph. -/
@[simp] theorem localComplement_involutive {V : Type*} (graph : SimpleGraph V) (center : V) :
    localComplement (localComplement graph center) center = graph := by
  classical
  ext v w
  change (if (localComplement graph center).Adj center v ∧
      (localComplement graph center).Adj center w ∧ v ≠ w then
      ¬ (localComplement graph center).Adj v w else (localComplement graph center).Adj v w) ↔ _
  simp only [adj_center]
  by_cases h : graph.Adj center v ∧ graph.Adj center w ∧ v ≠ w <;>
    simp [localComplement, h]

/-- Pivot in the order of the three local complementations from Definition 4.3. -/
noncomputable def pivot {V : Type*} (graph : SimpleGraph V) (u v : V) : SimpleGraph V :=
  localComplement (localComplement (localComplement graph u) v) u

/-- Repeating the pivot at the same ordered pair restores the input graph. -/
theorem pivot_involutive {V : Type*} (graph : SimpleGraph V) (u v : V) :
    pivot (pivot graph u v) u v = graph := by
  simp [pivot]

end QatlibQuantumCircuits.GraphZx20
