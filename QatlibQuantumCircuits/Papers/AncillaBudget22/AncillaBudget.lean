module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The depth budget as workspace grows

The controlled and general preparation study arXiv:2202.11302v3,
Theorem 2, gives a depth bound of the form n plus 2^n/(n+m).
-/

@[expose] public section

namespace QatlibQuantumCircuits.AncillaBudget22

/-- The arithmetic expression in the state-preparation depth bound. -/
noncomputable def preparationBudget (qubits ancillas : ℕ) : ℝ :=
  qubits + (2 : ℝ) ^ qubits / (qubits + (ancillas : ℝ))

/-- Increasing the workspace can only decrease the arithmetic depth budget. -/
theorem preparationBudget_antitone (qubits : ℕ) (positive : 0 < qubits) :
    Antitone (preparationBudget qubits) := by
  intro small large h
  have hqubits : (0 : ℝ) < qubits := by exact_mod_cast positive
  have hcast : (small : ℝ) ≤ large := by exact_mod_cast h
  unfold preparationBudget
  apply add_le_add_right
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Once the workspace denominator covers 2^n/n, the preparation
budget is at most twice the qubit count. -/
theorem preparationBudget_le_twice (qubits ancillas : ℕ) (positive : 0 < qubits)
    (available : (2 : ℝ) ^ qubits ≤ (qubits : ℝ) * (qubits + (ancillas : ℝ))) :
    preparationBudget qubits ancillas ≤ 2 * (qubits : ℝ) := by
  have hqubits : (0 : ℝ) < qubits := by exact_mod_cast positive
  have budget : (2 : ℝ) ^ qubits / (qubits + (ancillas : ℝ)) ≤ qubits :=
    (div_le_iff₀ (by positivity)).2 available
  unfold preparationBudget
  linarith

end QatlibQuantumCircuits.AncillaBudget22
