module

public import QatlibQuantumCircuits.Papers.GraphCnot23.Elimination
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Execution
import QatlibQuantumCircuits.Papers.GreedyCnot22.CompiledReverse

/-!
# Compiling nearest-neighbour elimination to a quantum circuit

Chen et al., arXiv:2310.00592v2, §IV.B. Apply the reverse-trace theorem
of GreedyCnot22 to the constructed trace. The matrix, basis action, query
count and two-wire gate count all refer to the same word.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CostModels.Reflection
open QatlibQuantumCircuits.BinaryCircuit

namespace QatlibQuantumCircuits.GraphCnot23

/-- Every invertible n-wire binary map is implemented on a connected
undirected device with no queries and at most 2n(n−1) adjacent CNOTs.
The exact amplitude action uses the inverse permutation of the labels. -/
theorem execute_synthesis {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.Preconnected)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (inv : IsUnit M) :
    ∃ ws : List (Cnot (Fin n)), OnEdges G Finset.univ ws ∧ circuitParity ws = M ∧
      (∀ r : Reg n, Run 1 (compile ws) (Ket r) = Ket (decode (M *ᵥ encode r))) ∧
      (∀ (ψ : QState (Reg n)) (r : Reg n),
        Run 1 (compile ws) ψ r = ψ (decode ((↑inv.unit⁻¹ : Matrix _ _ _) *ᵥ encode r))) ∧
      IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
      GateCount (compile ws) = ws.length ∧ count pair (gates ws) = ws.length ∧
      ws.length ≤ 2 * n * (n - 1) := by
  obtain ⟨_, gs, _, trace, legal, eq, bound⟩ := graph_synthesis h M inv
  obtain ⟨basis, unit, query, gates, pairs⟩ :=
    GreedyCnot22.execute_reverse gs M trace.correct.2.1
  have back : circuitParity gs = (↑inv.unit⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) := by
    have hm := congrArg (fun A => A * (↑inv.unit⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)))
      trace.correct.2.1
    have hright : M * (↑inv.unit⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := inv.unit.mul_inv
    simpa only [mul_assoc, hright, mul_one, one_mul] using hm
  refine ⟨gs.reverse, legal, eq, basis, ?_, unit, query, by simpa, by simpa, ?_⟩
  · intro ψ r
    rw [execute_amplitudes, List.reverse_reverse, permute, back]
  · simpa only [List.length_reverse, Fintype.card_fin] using bound

end QatlibQuantumCircuits.GraphCnot23
