module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Leading-depth savings in two-dimensional addition

arXiv:1304.0432v1, optimized and earlier depth formulas.
-/

@[expose] public section

namespace QatlibQuantumCircuits.LocalAdder13

/-- Numerical depth model with the stated leading coefficient and offset. -/
noncomputable def depth (coefficient offset width : ℝ) : ℝ :=
  coefficient * Real.sqrt width + offset

/-- The full difference between the specified 140 and 92 coefficient
models separates the leading savings from the offsets. -/
theorem savings (width earlierOffset updateOffset : ℝ) :
    depth 140 earlierOffset width - depth 92 updateOffset width =
      48 * Real.sqrt width + (earlierOffset - updateOffset) := by
  unfold depth
  ring

/-- At any positive width, equal or smaller updated offset gives
a strict improvement of the depth expression. -/
theorem strict_improvement (width earlierOffset updateOffset : ℝ)
    (hWidth : 0 < width) (hOffset : updateOffset ≤ earlierOffset) :
    depth 92 updateOffset width < depth 140 earlierOffset width := by
  apply sub_pos.mp
  rw [savings]
  linarith [Real.sqrt_pos.2 hWidth]

end QatlibQuantumCircuits.LocalAdder13
