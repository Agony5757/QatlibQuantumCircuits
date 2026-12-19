module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.RowElimination
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Execution

/-!
# Executing the trace returned by row elimination

Goubault de Brugière et al., arXiv:2201.06508v1, Sections 2.3 and 3.1.
The input certificate records successful elimination. The theorem makes
no claim about termination of a particular pivot policy.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CostModels.Reflection
open QatlibQuantumCircuits.BinaryCircuit

namespace QatlibQuantumCircuits.GreedyCnot22

/-- Reversing the elimination list synthesizes the requested basis map with the same gate count. -/
theorem execute_reverse {n : ℕ} (gs : List (Cnot (Fin n)))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (done : circuitParity gs * A = 1) :
    (∀ r : Reg n, Run 1 (compile gs.reverse) (Ket r) = Ket (decode (A *ᵥ encode r))) ∧
    IsUnitaryCircuit (compile gs.reverse) ∧ QueryCount (compile gs.reverse) = 0 ∧
    GateCount (compile gs.reverse) = gs.length ∧ count pair (gates gs.reverse) = gs.length := by
  refine ⟨?_, by simpa only [List.length_reverse] using resources gs.reverse⟩
  intro r
  rw [execute, permute, reverse_synthesizes gs A done]

end QatlibQuantumCircuits.GreedyCnot22
