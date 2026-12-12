module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # Removing identical adjacent CNOTs

Oumarou, Paler and Basmadjian, arXiv:2007.10893v1, §III.C, CancelCNOT.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Quantify20

open BinaryCircuit

/-- Removing a selected adjacent CNOT pair preserves the Boolean label transformation
through any prefix and suffix. -/
theorem cancel_adjacent_cnot {V : Type*} [Fintype V] [DecidableEq V] (g : Cnot V)
    (before after : List (Cnot V)) :
    circuitParity (before ++ [g, g] ++ after) = circuitParity (before ++ after) := by
  have cancel : circuitParity [g, g] = 1 := by simpa [circuitParity] using g.parity_sq
  simp only [circuitParity_append, cancel, one_mul]

/-- Removing this selected pair lowers the CNOT count by two. -/
theorem cancel_adjacent_cnot_count {V : Type*} (g : Cnot V) (before after : List (Cnot V)) :
    (before ++ [g, g] ++ after).length = (before ++ after).length + 2 := by
  simp
  omega

end QatlibQuantumCircuits.Quantify20
