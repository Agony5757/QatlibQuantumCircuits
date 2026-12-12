module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # Commuting a phase gadget through a CNOT

Meijer-van de Griend and Duncan, arXiv:2004.06052v2, §2, Lemma 2.3
and the subsequent CNOT commutation rule. Parities are over the binary field.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RoutedPhase20

open BinaryCircuit
open scoped Matrix

variable {V : Type*} [DecidableEq V]

/-- The transpose of a CNOT parity matrix is the parity matrix with the two roles reversed. -/
theorem transpose_parity (g : Cnot V) :
    g.parityᵀ = (Cnot.mk g.target g.control g.distinct.symm).parity := by
  simp [Cnot.parity, Matrix.transvection, Matrix.transpose_single]

/-- When a phase gadget moves before a CNOT, its control coefficient is toggled
by its target coefficient. The parity, and hence the angle applied, is preserved. -/
theorem commute_gadget [Fintype V] (g : Cnot V) (r x : V → ZMod 2) :
    r ⬝ᵥ (g.parity *ᵥ x) =
      (Function.update r g.control (r g.control + r g.target)) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_parity]
  rw [Cnot.parity_mulVec]

end QatlibQuantumCircuits.RoutedPhase20
