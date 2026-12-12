module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # CNOT synthesis up to output relabelling

Tang, arXiv:2011.06760v1, Theorems III.1–2 and §III.A.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TokenCnot20

open BinaryCircuit
open scoped Matrix

variable {V : Type*} [Fintype V]

/-- Relabelling rows of a binary parity matrix permutes the output coordinates. -/
theorem row_relabel (A : Matrix V V (ZMod 2)) (p : Equiv.Perm V) (x : V → ZMod 2) :
    A.submatrix p id *ᵥ x = (A *ᵥ x) ∘ p := by
  rfl

/-- If elimination gates transform the target parity into identity rows in order `p`,
the reverse circuit maps the relabelled input to the original target output. -/
theorem reverse_routing [DecidableEq V]
    (gs : List (Cnot V)) (A : Matrix V V (ZMod 2)) (p : Equiv.Perm V)
    (eliminates : circuitParity gs * A = (1 : Matrix V V (ZMod 2)).submatrix p id)
    (x : V → ZMod 2) :
    circuitParity gs.reverse *ᵥ (x ∘ p) = A *ᵥ x := by
  have relabelled :
      x ∘ p = (1 : Matrix V V (ZMod 2)).submatrix p id *ᵥ x := by
    rw [row_relabel, Matrix.one_mulVec]
  rw [relabelled, ← eliminates, Matrix.mulVec_mulVec, ← mul_assoc,
    circuitParity_rev_mul, one_mul]

/-- Reducing the transpose to a permutation gives the transposed reverse word
for the target with output rows permuted. -/
theorem transpose_reduction [DecidableEq V] (gs : List (Cnot V))
    (A P : Matrix V V (ZMod 2)) (orthogonal : Pᵀ * P = 1)
    (eliminates : circuitParity gs * Aᵀ = Pᵀ) :
    (circuitParity gs.reverse)ᵀ = Pᵀ * A := by
  have identifies : Aᵀ = circuitParity gs.reverse * Pᵀ := by
    rw [← eliminates, ← mul_assoc, circuitParity_rev_mul, one_mul]
  have reverse_eq : Aᵀ * P = circuitParity gs.reverse := by
    calc
      Aᵀ * P = (circuitParity gs.reverse * Pᵀ) * P :=
        congrArg (· * P) identifies
      _ = circuitParity gs.reverse := by rw [mul_assoc, orthogonal, mul_one]
  rw [← reverse_eq, Matrix.transpose_mul, Matrix.transpose_transpose]

end QatlibQuantumCircuits.TokenCnot20
