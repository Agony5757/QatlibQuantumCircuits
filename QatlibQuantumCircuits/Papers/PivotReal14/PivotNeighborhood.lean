module

public import QatlibQuantumCircuits.Papers.GraphZx20.LocalComplement

/-! # A graph pivot exchanges the endpoint neighborhoods

Duncan and Perdrix, arXiv:1307.7048v2, §3 and Figure 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PivotReal14

open GraphZx20

/-- After pivoting an edge, the first endpoint is adjacent to each original neighbor of the
second endpoint outside that edge, and only to those vertices. -/
theorem pivot_first_endpoint {V : Type*} (graph : SimpleGraph V) {u v w : V}
    (edge : graph.Adj u v) (hw : w ≠ u) :
    (pivot graph u v).Adj u w ↔ (w = v ∨ graph.Adj v w) := by
  classical
  rw [pivot, adj_center]
  by_cases wv : w = v
  · subst w
    rw [SimpleGraph.adj_comm, adj_center, SimpleGraph.adj_comm, adj_center]
    simp [edge]
  · have vu := edge.symm
    have vw_ne : v ≠ w := Ne.symm wv
    by_cases uw : graph.Adj u w <;> by_cases vw : graph.Adj v w <;>
      simp [localComplement, edge, vu, edge.ne.symm, hw.symm, wv, vw_ne, uw, vw]

/-- The second endpoint inherits the first endpoint's adjacencies away from the pivot edge. -/
theorem pivot_second_endpoint {V : Type*} (graph : SimpleGraph V) {u v w : V}
    (edge : graph.Adj u v) (hw : w ≠ v) :
    (pivot graph u v).Adj v w ↔ (w = u ∨ graph.Adj u w) := by
  classical
  by_cases wu : w = u
  · subst w
    rw [SimpleGraph.adj_comm, pivot_first_endpoint graph edge edge.ne.symm]
    simp
  · have uw_ne : u ≠ w := Ne.symm wu
    have vu := edge.symm
    by_cases uw : graph.Adj u w <;> by_cases vw : graph.Adj v w <;>
      simp [pivot, localComplement, edge, vu, edge.ne.symm, hw.symm, wu, uw_ne, uw, vw]

end QatlibQuantumCircuits.PivotReal14
