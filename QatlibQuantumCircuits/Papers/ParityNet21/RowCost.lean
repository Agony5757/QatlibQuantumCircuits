module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-! # Additive row weights of parity networks

Vandaele, Martiel and Goubault de Brugière, arXiv:2104.00934v1, §3.1,
Definition 3 and the weight identity following it.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParityNet21

open BinaryCircuit
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Type*}

/-- After one CNOT, the total of any integer-valued row weight changes by
the new target-row weight minus the previous target-row weight. -/
theorem weight_delta (weight : (J → ZMod 2) → ℤ) (A : Matrix V J (ZMod 2)) (g : Cnot V) :
    (∑ i, weight ((g.parity * A) i)) =
      (∑ i, weight (A i)) + (weight (A g.target + A g.control) - weight (A g.target)) := by
  classical
  rw [Cnot.parity_mul]
  have split := Finset.sum_erase_add (s := Finset.univ) (f := fun i => weight (A i))
    (Finset.mem_univ g.target)
  have updated := Finset.sum_erase_add (s := Finset.univ)
    (f := fun i => weight ((A.updateRow g.target (A g.target + A g.control)) i))
    (Finset.mem_univ g.target)
  have unchanged :
      (∑ i ∈ Finset.univ.erase g.target, weight ((A.updateRow g.target (A g.target + A g.control)) i)) =
      ∑ i ∈ Finset.univ.erase g.target, weight (A i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
  rw [unchanged, Matrix.updateRow_self] at updated
  rw [← updated, ← split, add_assoc, add_comm (weight (A g.target)), sub_add_cancel]

end QatlibQuantumCircuits.ParityNet21
