module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
public import Mathlib.Basic.Complex.Basic

/-! # Commuting a diagonal control phase through CNOT

Hao et al., arXiv:2503.15843v2, §3.4, commute a Z rotation on the
control through CNOT, enabling adjacent single-qubit rotations to merge.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Trasyn25

open BinaryCircuit Matrix

/-- In the computational-basis model, applying a control-dependent
phase before or after CNOT gives the same label and coefficient. -/
theorem control_phase_commutes {Wire : Type*} [Fintype Wire] [DecidableEq Wire]
    (gate : Cnot Wire) (labels : Wire → ZMod 2) (phase : ZMod 2 → ℂ) (amplitude : ℂ) :
    (gate.parity *ᵥ labels, phase ((gate.parity *ᵥ labels) gate.control) * amplitude) =
      (gate.parity *ᵥ labels, phase (labels gate.control) * amplitude) := by
  have invariant : (gate.parity *ᵥ labels) gate.control = labels gate.control := by
    rw [gate.parity_mulVec]
    simp [gate.distinct]
  rw [invariant]

end QatlibQuantumCircuits.Trasyn25
