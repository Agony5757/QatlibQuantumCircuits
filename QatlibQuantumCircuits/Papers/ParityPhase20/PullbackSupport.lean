module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # Transposed support under parity-phase conjugation

de Beaudrap, Bian and Wang, arXiv:1911.09039v2, Eq. (4b).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParityPhase20

open BinaryCircuit
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pulling a parity back through a CNOT multiplies its support mask by the transposed parity
matrix. The CNOT is involutive, so the same substitution applies to conjugation. -/
theorem cnot_pullback_parity (gate : Cnot V) (mask x : V → ZMod 2) :
    (gate.parityᵀ *ᵥ mask) ⬝ᵥ x = mask ⬝ᵥ (gate.parity *ᵥ x) := by
  rw [dotProduct_comm (gate.parityᵀ *ᵥ mask), Matrix.dotProduct_transpose_mulVec]

/-- The same pullback law holds for any coefficient chosen as a function of the parity. -/
theorem cnot_pullback_phase {R : Type*} (gate : Cnot V) (phase : ZMod 2 → R)
    (mask x : V → ZMod 2) :
    phase (mask ⬝ᵥ (gate.parity *ᵥ x)) = phase ((gate.parityᵀ *ᵥ mask) ⬝ᵥ x) :=
  congrArg phase (cnot_pullback_parity gate mask x).symm

end QatlibQuantumCircuits.ParityPhase20
