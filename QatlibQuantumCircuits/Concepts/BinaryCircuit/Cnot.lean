module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # CNOT on binary computational-basis labels and parity matrices -/

@[expose] public section

namespace QatlibQuantumCircuits.BinaryCircuit

open scoped Matrix

/-- A CNOT has an ordered pair of distinct control and target wires. -/
structure Cnot (V : Type*) where
  /-- The wire whose bit is read. -/
  control : V
  /-- The wire whose bit is toggled. -/
  target : V
  /-- The control and target are separate wires. -/
  distinct : control ≠ target

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The parity matrix of a CNOT, acting on column vectors of bits. -/
def Cnot.parity (g : Cnot V) : Matrix V V (ZMod 2) :=
  Matrix.transvection g.target g.control 1

/-- A CNOT adds the control bit to the target modulo two and fixes the other bits. -/
theorem Cnot.parity_mulVec (g : Cnot V) (x : V → ZMod 2) :
    g.parity *ᵥ x = Function.update x g.target (x g.target + x g.control) := by
  rw [parity, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec, one_mul]
  funext i
  by_cases hi : i = g.target
  · subst i
    simp
  · simp [hi]

/-- Applying a CNOT to the output of a parity matrix adds its control row to its target row. -/
theorem Cnot.parity_mul (g : Cnot V) {J : Type*} (A : Matrix V J (ZMod 2)) :
    g.parity * A = A.updateRow g.target (A g.target + A g.control) := by
  ext i j
  by_cases hi : i = g.target
  · subst i
    simp [parity]
  · simp [parity, hi]

/-- A CNOT is its own inverse as a binary parity matrix. -/
theorem Cnot.parity_sq (g : Cnot V) : g.parity * g.parity = 1 := by
  rw [parity, Matrix.transvection_mul_transvection_same _ _ g.distinct.symm]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, Matrix.transvection_zero]

/-- Evaluate a list of gates in execution order, with the last gate multiplying on the left. -/
def circuitParity (gs : List (Cnot V)) : Matrix V V (ZMod 2) :=
  (gs.reverse.map Cnot.parity).prod

/-- Running the first list and then the second composes their parity matrices. -/
theorem circuitParity_append (gs hs : List (Cnot V)) :
    circuitParity (gs ++ hs) = circuitParity hs * circuitParity gs := by
  simp [circuitParity, List.reverse_append]

/-- A word of CNOTs followed by its reversal acts as the identity. -/
theorem circuitParity_rev_mul (gs : List (Cnot V)) :
    circuitParity gs.reverse * circuitParity gs = 1 := by
  induction gs with
  | nil => simp [circuitParity]
  | cons g gs ih =>
    rw [List.reverse_cons]
    change circuitParity (gs.reverse ++ [g]) * circuitParity ([g] ++ gs) = 1
    rw [circuitParity_append, circuitParity_append, mul_assoc, ← mul_assoc (circuitParity gs.reverse),
      ih, one_mul]
    simpa [circuitParity] using g.parity_sq

end QatlibQuantumCircuits.BinaryCircuit
