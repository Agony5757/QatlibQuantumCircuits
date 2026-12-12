module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # Commuting CNOT layers with disjoint control and target roles

Villoria, Basold and Laarman, arXiv:2507.20694v2, §4.2,
the disjoint-role condition in Proposition 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GlobalGate25

open BinaryCircuit

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two CNOTs commute in binary parity semantics when neither control is
the other CNOT's target. Sharing a control or sharing a target is permitted. -/
theorem commute_disjoint_roles (g h : Cnot I)
    (hg : g.control ≠ h.target) (hh : h.control ≠ g.target) :
    g.parity * h.parity = h.parity * g.parity := by
  simp [Cnot.parity, Matrix.transvection, Matrix.add_mul, Matrix.mul_add, hg, hh,
    add_comm, add_left_comm]

end QatlibQuantumCircuits.GlobalGate25
