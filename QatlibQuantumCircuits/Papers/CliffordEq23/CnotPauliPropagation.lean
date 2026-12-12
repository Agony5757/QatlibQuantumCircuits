module

public import QatlibQuantumCircuits.Papers.GraphicalCss23.CssOrthogonality
public import QatlibQuantumCircuits.Papers.ParityPhase20.PullbackSupport

/-! # Binary Pauli propagation in Clifford circuit checking

Thanos, Coopmans and Laarman, arXiv:2308.01206v1, Table 1
and §3, Pauli conjugation checks.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CliffordEq23

open BinaryCircuit GraphicalCss23
open scoped Matrix

/-- Evaluate an amplitude function at the label transformed by a CNOT. -/
def cnotAction {V : Type*} [Fintype V] [DecidableEq V] (g : Cnot V)
    (f : (V → ZMod 2) → ℂ) (label : V → ZMod 2) : ℂ :=
  f (g.parity *ᵥ label)

/-- A Z support propagates through CNOT by the transposed binary matrix. -/
theorem propagate_z {V : Type*} [Fintype V] [DecidableEq V] (g : Cnot V)
    (b : V → ZMod 2) (f : (V → ZMod 2) → ℂ) :
    cnotAction g (zAction b f) = zAction (g.parityᵀ *ᵥ b) (cnotAction g f) := by
  funext x
  simp only [cnotAction, zAction, ParityPhase20.cnot_pullback_parity]

/-- An X support propagates through CNOT by its binary matrix. -/
theorem propagate_x {V : Type*} [Fintype V] [DecidableEq V] (g : Cnot V)
    (a : V → ZMod 2) (f : (V → ZMod 2) → ℂ) :
    cnotAction g (xAction a f) = xAction (g.parity *ᵥ a) (cnotAction g f) := by
  funext x
  simp only [cnotAction, xAction, Matrix.mulVec_add]
  rw [Matrix.mulVec_mulVec, g.parity_sq, Matrix.one_mulVec]

end QatlibQuantumCircuits.CliffordEq23
