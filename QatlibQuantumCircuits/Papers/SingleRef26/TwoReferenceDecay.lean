module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Two-qubit simultaneous local-reference decay

Simakov and collaborators, arXiv:2603.05422v2, Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SingleRef26

/-- Eq. (5) for two qubits, written in terms of their powers at the chosen depth. -/
noncomputable def twoReferences (a b : ℝ) : ℝ :=
  (4 * (2 + a) * (2 + b) + 9 - (3 + a) * (3 + b) - 16) / 13

/-- The local-reference fidelity contains an exact joint decay term
in addition to the two individual contributions. -/
theorem two_reference_expansion (a b : ℝ) :
    twoReferences a b = (5 * a + 5 * b + 3 * a * b) / 13 := by
  unfold twoReferences
  ring

/-- Even with equal one-qubit rates, the second depth differs from
the square of the first by the explicit mixture variance. -/
theorem equal_rates_second_gap (p : ℝ) :
    twoReferences (p ^ 2) (p ^ 2) - (twoReferences p p) ^ 2 =
      (30 / 169) * (p - p ^ 2) ^ 2 := by
  rw [two_reference_expansion, two_reference_expansion]
  ring

end QatlibQuantumCircuits.SingleRef26
