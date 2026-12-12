module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # CNOT synthesis by reversing elimination and counting padded circuits

Patel, Markov and Hayes, arXiv:quant-ph/0302002v1, §2 and Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.LinearCnot03

open BinaryCircuit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reversing an elimination word that reduces a binary matrix to the identity synthesizes it. -/
theorem synthesize_reverse (gs : List (Cnot V)) (A : Matrix V V (ZMod 2))
    (eliminates : circuitParity gs * A = 1) : circuitParity gs.reverse = A := by
  calc
    circuitParity gs.reverse = circuitParity gs.reverse * (circuitParity gs * A) := by
      rw [eliminates, mul_one]
    _ = A := by rw [← mul_assoc, circuitParity_rev_mul, one_mul]

/-- A padded circuit of depth at most `d` uses one alphabet letter per slot,
where `none` is the identity and the other letters are the available gates. -/
def paddedRun {G M : Type*} [Monoid M] (gate : G → M) {d : ℕ}
    (word : Fin d → Option G) : M :=
  ((List.ofFn word).reverse.map fun letter => letter.elim 1 gate).prod

/-- Any finite transformation set covered by these padded words has at most
`(card G + 1)^d` elements, with the extra letter used for padding. -/
theorem padded_count {G M : Type*} [Fintype G] [Fintype M] [Monoid M]
    (gate : G → M) (d : ℕ) (covers : Function.Surjective (paddedRun gate (d := d))) :
    Fintype.card M ≤ (Fintype.card G + 1) ^ d := by
  simpa using Fintype.card_le_of_surjective _ covers

end QatlibQuantumCircuits.LinearCnot03
