module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Parameter budgets of the flag decomposition

The flag synthesis article arXiv:2603.20376v1, the flag discussion and
Figure 1, separate a diagonal block from the complete flag parameters.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.FlagSynth26

/-- Summing two real parameters per preceding pair yields the complete-flag
parameter budget in dimension `dimension`. -/
theorem flag_stage_count (dimension : ℕ) :
    (∑ i ∈ Finset.range dimension, 2 * i) = dimension * (dimension - 1) := by
  induction dimension with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      cases n with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel]
          ring

/-- For qubit dimension the flag budget and diagonal budget together give
the full unitary parameter count. -/
theorem qubit_parameter_split (qubits : ℕ) :
    (∑ i ∈ Finset.range (2 ^ qubits), 2 * i) = 4 ^ qubits - 2 ^ qubits ∧
      (∑ i ∈ Finset.range (2 ^ qubits), 2 * i) + 2 ^ qubits = 4 ^ qubits := by
  have square : (2 ^ qubits : ℕ) * (2 ^ qubits : ℕ) = 4 ^ qubits := by
    rw [← mul_pow]
    rfl
  have comparison : 2 ^ qubits ≤ 4 ^ qubits := Nat.pow_le_pow_left (by decide) qubits
  have count : (∑ i ∈ Finset.range (2 ^ qubits), 2 * i) = 4 ^ qubits - 2 ^ qubits := by
    rw [flag_stage_count, Nat.mul_sub_left_distrib, mul_one, square]
  exact ⟨count, by omega⟩

end QatlibQuantumCircuits.FlagSynth26
