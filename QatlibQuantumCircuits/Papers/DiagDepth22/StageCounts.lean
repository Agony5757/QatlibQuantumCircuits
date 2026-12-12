module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Gate counts in the Gray-code stages

The diagonal synthesis study arXiv:2212.01002v1, §3.2, Theorem 1 and Figure 3.
The rotation stage sizes are 1, 2, 4, and so on. The stage with one
rotation uses no CNOTs, and the remaining Gray-code cycles use one per slot.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.DiagDepth22

/-- The rotation stages sum to the stated number of single-qubit rotations. -/
theorem rotation_stages (qubits : ℕ) :
    (∑ i ∈ Finset.range qubits, 2 ^ i : ℕ) = 2 ^ qubits - 1 := by
  induction qubits with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have positive : 0 < 2 ^ n := Nat.two_pow_pos n
      omega

/-- The CNOT stages, starting at the first nontrivial Gray cycle, sum to
the stated CNOT count for a positive number of qubits. -/
theorem cnot_stages (otherQubits : ℕ) :
    (∑ i ∈ Finset.range otherQubits, 2 ^ (i + 1) : ℕ) = 2 ^ (otherQubits + 1) - 2 := by
  induction otherQubits with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ (2 : ℕ) (n + 1)]
      have atLeastTwo : 2 ≤ 2 ^ (n + 1) := by
        rw [pow_succ]
        have positive : 0 < 2 ^ n := Nat.two_pow_pos n
        omega
      omega

end QatlibQuantumCircuits.DiagDepth22
