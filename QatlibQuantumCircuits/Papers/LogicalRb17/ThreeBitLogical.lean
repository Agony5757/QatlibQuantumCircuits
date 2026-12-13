module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Logical fidelity in the three-qubit bit-flip example

Combes and collaborators, arXiv:1702.03688v1, §4.1, Eqs. (13a)–(14c).
-/

@[expose] public section

namespace QatlibQuantumCircuits.LogicalRb17

/-- With ideal majority recovery, two or three independent flips are logical
failures. Correcting the average qubit fidelity gives the source's cubic. -/
theorem recovered_logical_fidelity (p : ℝ) :
    1 - (2 / 3 : ℝ) * (3 * p ^ 2 * (1 - p) + p ^ 3) =
      1 - 2 * p ^ 2 + (4 / 3) * p ^ 3 := by ring

/-- Accepting only the zero-flip branch gives the no-recovery expression
used in the source's comparison. -/
theorem unrecovered_logical_fidelity (p : ℝ) :
    1 - (2 / 3 : ℝ) * (1 - (1 - p) ^ 3) =
      1 - 2 * p + 2 * p ^ 2 - (2 / 3) * p ^ 3 := by ring

/-- The difference between the two fidelities is the weight of single flips
with the average-fidelity factor. -/
theorem recovery_gain (p : ℝ) :
    (1 - 2 * p ^ 2 + (4 / 3) * p ^ 3) -
      (1 - 2 * p + 2 * p ^ 2 - (2 / 3) * p ^ 3) = 2 * p * (1 - p) ^ 2 := by ring

end QatlibQuantumCircuits.LogicalRb17
