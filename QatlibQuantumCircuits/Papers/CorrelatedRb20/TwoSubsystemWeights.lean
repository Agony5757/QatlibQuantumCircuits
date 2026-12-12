module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Recovery of two-subsystem Pauli support weights

McKay and collaborators, arXiv:2003.02354v1, Eqs. (7), (9), and (12)–(13).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CorrelatedRb20

open scoped BigOperators

/-- On one qubit the nonidentity Pauli average has one commuting and two
anticommuting terms when the observable is nonidentity. -/
noncomputable def localFactor (observableSupported errorSupported : Fin 2) : ℝ :=
  if observableSupported = 1 ∧ errorSupported = 1 then -1 / 3 else 1

/-- For two separately twirled qubits, each support weight contributes the
product of its local Pauli eigenvalues to the chosen observable support. -/
noncomputable def rate (w : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ a, ∑ b, w a b * localFactor i a * localFactor j b

/-- The measured inclusion-exclusion contrast isolates the joint support mass. -/
theorem joint_weight_from_rates (w : Fin 2 → Fin 2 → ℝ) :
    w 1 1 = 9 / 16 * (rate w 1 1 - rate w 1 0 - rate w 0 1 + rate w 0 0) := by
  norm_num [rate, localFactor, Fin.sum_univ_two]
  ring

end QatlibQuantumCircuits.CorrelatedRb20
