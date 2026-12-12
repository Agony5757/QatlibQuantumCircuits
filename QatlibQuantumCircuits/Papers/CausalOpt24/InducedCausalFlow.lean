module

public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Restricting a causal successor to an induced open graph

Holker, arXiv:2312.02793v2, Definitions 11 and 18, and Theorem 20.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CausalOpt24

/-- The adjacency and order conditions for a causal successor on the nonoutput vertices.
Input exclusions are handled separately from these local conditions. -/
def CausalConditions {V : Type*} [PartialOrder V] (G : SimpleGraph V)
    (active : Set V) (successor : V → V) : Prop :=
  ∀ u ∈ active, G.Adj u (successor u) ∧ u ≤ successor u ∧
    ∀ v, G.Adj v (successor u) → u ≤ v

/-- A successor satisfying the causal conditions is injective on the active vertices. -/
theorem successor_injective {V : Type*} [PartialOrder V] {G : SimpleGraph V}
    {active : Set V} {successor : V → V} (h : CausalConditions G active successor) :
    Set.InjOn successor active := by
  intro a ha b hb same
  exact le_antisymm ((h a ha).2.2 b (same ▸ (h b hb).1))
    ((h b hb).2.2 a (same ▸ (h a ha).1))

/-- Retain a restricted successor whenever it lies in the induced subgraph. Its value
at an outgoing boundary vertex is unused. -/
noncomputable def restrictSuccessor {V : Type*} (subset : Set V) (successor : V → V)
    (u : subset) : subset := by
  classical
  exact if h : successor u ∈ subset then ⟨successor u, h⟩ else u

/-- The original order and successor continue to satisfy the causal conditions on
vertices whose successors stay inside the induced subgraph. -/
theorem induced_causal_conditions {V : Type*} [PartialOrder V] {G : SimpleGraph V}
    {active : Set V} {successor : V → V} (h : CausalConditions G active successor)
    (subset : Set V) :
    CausalConditions (G.induce subset)
      {u : subset | (u : V) ∈ active ∧ successor u ∈ subset}
      (restrictSuccessor subset successor) := by
  classical
  intro u hu
  obtain ⟨ha, hs⟩ := hu
  have choose : restrictSuccessor subset successor u = ⟨successor u, hs⟩ := by
    simp [restrictSuccessor, hs]
  rw [choose]
  exact ⟨(h u ha).1, (h u ha).2.1, fun v => (h u ha).2.2 v⟩

end QatlibQuantumCircuits.CausalOpt24
