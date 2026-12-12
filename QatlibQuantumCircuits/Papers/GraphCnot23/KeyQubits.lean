module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-!
# Connectivity and the Boolean action in nearest-neighbor CNOT synthesis

Chen et al., arXiv:2310.00592v2, §II.C and §III.B (Lemma 1, Definition 1 and Algorithm 1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open BinaryCircuit

/-- In a finite connected coupling graph with at least two wires, there are two distinct
physical qubits each of which can be removed while keeping the other wires connected. -/
theorem two_key_qubits {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ u v : V, u ≠ v ∧ (G.induce ({u}ᶜ : Set V)).Connected ∧
      (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  exact ⟨u, v, huv,
    (hT.connected.induce_compl_singleton_of_degree_eq_one hu).mono (fun _ _ h => hTG h),
    (hT.connected.induce_compl_singleton_of_degree_eq_one hv).mono (fun _ _ h => hTG h)⟩

/-- An allowed physical CNOT acts by the row and column XOR operations used in elimination. -/
theorem edge_cnot_elimination {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {control target : V} (edge : G.Adj control target)
    (A : Matrix V V (ZMod 2)) :
    let g : Cnot V := ⟨control, target, edge.ne⟩
    g.parity * A = A.updateRow target (A target + A control) ∧
      A * g.parity = A.updateCol control (fun i => A i control + A i target) := by
  dsimp
  refine ⟨Cnot.parity_mul _ _, ?_⟩
  ext i j
  by_cases hj : j = control
  · subst j
    simp [Cnot.parity]
  · simp [Cnot.parity, hj]

end QatlibQuantumCircuits.GraphCnot23
