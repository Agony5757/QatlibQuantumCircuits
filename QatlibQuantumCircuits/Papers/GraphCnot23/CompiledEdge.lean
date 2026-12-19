module

public import QatlibQuantumCircuits.Papers.GraphCnot23.KeyQubits
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Execution

/-!
# Physical edges as compiled row operations

Chen et al., arXiv:2310.00592v2, Sections II.C and IV. A supplied numbering
transports an allowed directed instruction from a coupling graph to a register.
No routing guarantee for a nonadjacent pair is assumed.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CostModels.Reflection
open QatlibQuantumCircuits.BinaryCircuit

namespace QatlibQuantumCircuits.GraphCnot23

variable {V : Type*} {n : ℕ} {G : SimpleGraph V} {a b : V}

/-- Number one physical edge while keeping the source wire as control. -/
def edgeGate (e : V ≃ Fin n) (edge : G.Adj a b) : Cnot (Fin n) :=
  Cnot.number e ⟨a, b, edge.ne⟩

/-- The same edge supplies the binary row update, its quantum action, and its cost. -/
theorem edge_execution (e : V ≃ Fin n) (edge : G.Adj a b)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r : Reg n) :
    let g := edgeGate e edge
    let B := A.updateRow (e b) (A (e b) + A (e a))
    let gs := [g]
    circuitParity gs * A = B ∧
    Run 1 (compile gs) (Ket (decode (A *ᵥ encode r))) = Ket (decode (B *ᵥ encode r)) ∧
    QueryCount (compile gs) = 0 ∧ GateCount (compile gs) = 1 ∧ count pair (gates gs) = 1 := by
  let gs := [edgeGate e edge]
  have ha : (G.map e.toEmbedding).Adj (e a) (e b) := SimpleGraph.map_adj_apply.mpr edge
  have row : circuitParity gs * A = A.updateRow (e b) (A (e b) + A (e a)) := by
    have hs : circuitParity gs = (edgeGate e edge).parity := by simp [gs, circuitParity]
    rw [hs]
    exact (edge_cnot_elimination ha A).1
  refine ⟨row, ?_, (resources gs).2⟩
  change Run 1 (compile gs) _ = _
  rw [execute, permute, encode_decode, Matrix.mulVec_mulVec, row]

end QatlibQuantumCircuits.GraphCnot23
