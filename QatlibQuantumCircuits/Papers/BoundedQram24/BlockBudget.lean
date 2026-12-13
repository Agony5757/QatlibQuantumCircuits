module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Numeric budget of equal-capacity quantum search blocks. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.BoundedQram24

/-- For arbitrary nonnegative block count and positive capacity, the scalar formulas for the
two expressions coincide. -/
theorem equal_block_budget (blocks : ℕ) (capacity : ℝ) (h : 0 < capacity) :
    (blocks : ℝ) * Real.sqrt capacity =
      ((blocks : ℝ) * capacity) / Real.sqrt capacity := by
  field_simp [ne_of_gt (Real.sqrt_pos.2 h)]
  rw [Real.sq_sqrt h.le]

/-- For fixed nonnegative total size the budget is monotone decreasing as positive block
capacity increases. -/
theorem larger_block_budget (items small large : ℝ) (hi : 0 ≤ items)
    (hs : 0 < small) (h : small ≤ large) :
    items / Real.sqrt large ≤ items / Real.sqrt small :=
  div_le_div_of_nonneg_left hi (Real.sqrt_pos.2 hs) (Real.sqrt_le_sqrt h)

end QatlibQuantumCircuits.BoundedQram24
