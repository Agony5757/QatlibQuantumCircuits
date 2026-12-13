module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Wire completion time and the incremental cost of SWAP absorption. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.Canopus26

/-- When both operands are free, the gate begins and adds its synthesis duration. -/
def completion (wireA wireB cost : ℝ) : ℝ := max wireA wireB + cost

/-- For arbitrary real durations the maximum availability gives the earliest compatible
completion of a gate of fixed cost. -/
theorem earliest_completion (wireA wireB cost start : ℝ)
    (ha : wireA ≤ start) (hb : wireB ≤ start) :
    completion wireA wireB cost ≤ start + cost := by
  have hm := max_le ha hb
  unfold completion
  linarith

/-- The scalar mirror update wins over a separate SWAP exactly when the mirrored cost is below
the sum of the original synthesis cost and separate SWAP cost. -/
theorem absorption_cheaper_iff (wireA wireB base mirrored swap : ℝ) :
    completion wireA wireB (mirrored - base) < completion wireA wireB swap ↔
      mirrored < base + swap := by
  unfold completion
  constructor <;> intro h <;> linarith

end QatlibQuantumCircuits.Canopus26
