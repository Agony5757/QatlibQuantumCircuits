module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Depth of a bipartite CNOT layer

Budhathoki and Steinwandt, arXiv:1401.2437v1, §2.1, the edge-coloring step.
A matrix entry equal to one specifies a CNOT between its row and column wires.
-/

@[expose] public section

namespace QatlibQuantumCircuits.BinaryDepth14

/-- A gate in the bipartite support graph of a binary matrix. -/
abbrev Edge {Row Col : Type*} (matrix : Matrix Row Col (ZMod 2)) :=
  {edge : Row × Col // matrix edge.1 edge.2 = 1}

/-- Distinct gates placed in the same slice use distinct controls and targets. -/
def DisjointSlots {Row Col : Type*} {matrix : Matrix Row Col (ZMod 2)} {depth : ℕ}
    (slot : Edge matrix → Fin depth) : Prop :=
  ∀ a b, slot a = slot b → a ≠ b → a.val.1 ≠ b.val.1 ∧ a.val.2 ≠ b.val.2

/-- Every row and every column has weight at most the number of slices in
a disjoint schedule of the corresponding gate support. -/
theorem occupancy_le_depth {Row Col : Type*} [Fintype Row] [Fintype Col]
    {matrix : Matrix Row Col (ZMod 2)} {depth : ℕ}
    (slot : Edge matrix → Fin depth) (valid : DisjointSlots slot) :
    (∀ row : Row, Fintype.card {col : Col // matrix row col = 1} ≤ depth) ∧
      (∀ col : Col, Fintype.card {row : Row // matrix row col = 1} ≤ depth) := by
  constructor
  · intro row
    let incident (col : {col : Col // matrix row col = 1}) : Edge matrix := ⟨(row, col), col.property⟩
    have injective : Function.Injective (fun col => slot (incident col)) := by
      intro first second same
      by_contra distinct
      have edgesDistinct : incident first ≠ incident second :=
        fun h => distinct (Subtype.ext (congrArg (fun edge : Edge matrix => edge.val.2) h))
      exact (valid _ _ same edgesDistinct).1 rfl
    simpa using Fintype.card_le_of_injective _ injective
  · intro col
    let incident (row : {row : Row // matrix row col = 1}) : Edge matrix := ⟨(row, col), row.property⟩
    have injective : Function.Injective (fun row => slot (incident row)) := by
      intro first second same
      by_contra distinct
      have edgesDistinct : incident first ≠ incident second :=
        fun h => distinct (Subtype.ext (congrArg (fun edge : Edge matrix => edge.val.1) h))
      exact (valid _ _ same edgesDistinct).2 rfl
    simpa using Fintype.card_le_of_injective _ injective

end QatlibQuantumCircuits.BinaryDepth14
