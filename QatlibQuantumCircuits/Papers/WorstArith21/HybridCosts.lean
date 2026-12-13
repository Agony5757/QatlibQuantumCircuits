module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! The mixed decomposition resource equations for the arithmetic multiplier. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.WorstArith21

/-- Depth from the first parallel layer followed by the sequential controlled adders. -/
theorem hybrid_depth (n : ℤ) :
    10 + (n - 1) * (7 * (3 * n + 2) + (2 * n - 3)) =
      10 + 7 * (3 * n ^ 2 - n - 2) + (2 * n - 3) * (n - 1) := by
  ring

/-- Width times T-depth for the hybrid design of Eqs. (11) and (12). -/
theorem hybrid_KQT (n : ℤ) :
    (4 * n + 1 + 4) * (3 + (n - 1) * (3 * n + 2)) =
      12 * n ^ 3 + 11 * n ^ 2 - n + 5 := by
  ring

end QatlibQuantumCircuits.WorstArith21
