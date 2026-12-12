module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Prod

/-! # Cardinality of the boundary of a cut in a signature graph

Vandaele, arXiv:2407.10171v1, Definition 3 and Eqs. (10)–(12).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QubitWidth24

/-- Oriented representatives of edges crossing from a prefix side to its complement. -/
noncomputable def cutEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (left : V → Bool) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ left p.1 = true ∧ left p.2 = false

/-- Swapping the two sides of an undirected cut preserves the boundary edge count. -/
theorem cut_size_swap_sides {V : Type*} [Fintype V] (G : SimpleGraph V) (left : V → Bool) :
    (cutEdges G (fun v => !left v)).card = (cutEdges G left).card := by
  classical
  have h : (cutEdges G left).map (Equiv.prodComm V V).toEmbedding =
      cutEdges G (fun v => !left v) := by
    ext p
    rcases p with ⟨a, b⟩
    rw [Finset.mem_map_equiv]
    simp [cutEdges, G.adj_comm b a, and_comm]
  rw [← h, Finset.card_map]

end QatlibQuantumCircuits.QubitWidth24
