module

public import Mathlib.Data.Nat.Basic

/-! # Integral parameter-counting thresholds

Ashhab et al., arXiv:2311.17298v3, Eqs. (1)–(2) and (9)–(10).
The claims here apply to the source's parameter budget.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RandomSynth23

/-- Additional parameters required for a normalized pure-state target. -/
def stateRequirement (qubits : ℕ) : ℕ := 2 ^ qubits - 1 - qubits

/-- Additional parameters required for a unitary target, up to global phase. -/
def unitaryRequirement (qubits : ℕ) : ℕ := 4 ^ qubits - 1 - 3 * qubits

/-- The CNOT and B-gate thresholds are precisely the integer budgets in
the four parameter-counting inequalities. -/
theorem parameter_thresholds (qubits gates : ℕ) :
    (stateRequirement qubits ≤ 2 * gates ↔ (stateRequirement qubits + 1) / 2 ≤ gates) ∧
    (unitaryRequirement qubits ≤ 4 * gates ↔ (unitaryRequirement qubits + 3) / 4 ≤ gates) ∧
    (stateRequirement qubits ≤ 3 * gates ↔ (stateRequirement qubits + 2) / 3 ≤ gates) ∧
    (unitaryRequirement qubits ≤ 6 * gates ↔ (unitaryRequirement qubits + 5) / 6 ≤ gates) := by
  omega

end QatlibQuantumCircuits.RandomSynth23
