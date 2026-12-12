module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The original dyadic depth recurrence

The multi-controlled synthesis paper arXiv:2407.05162v1, §II, Eq. (2),
compares the recurrence from the original construction with its optimized
recursion in Eq. (3). The bounds here index the recurrences by dyadic levels.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MultiCtrlDepth24

/-- The original recurrence gives a shifted geometric bound at every
dyadic level. -/
theorem dyadic_depth_bound (depth : ℕ → ℕ)
    (recurrence : ∀ k, depth (k + 1) ≤ 8 * depth k + 4) (k : ℕ) :
    7 * depth k + 4 ≤ 8 ^ k * (7 * depth 0 + 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have localBound := recurrence k
      have shifted : 7 * depth (k + 1) + 4 ≤ 8 * (7 * depth k + 4) := by omega
      calc
        _ ≤ 8 * (7 * depth k + 4) := shifted
        _ ≤ 8 * (8 ^ k * (7 * depth 0 + 4)) := Nat.mul_le_mul_left 8 ih
        _ = _ := by rw [pow_succ]; ring

/-- The positive root of the optimized recurrence's characteristic equation. -/
noncomputable def optimizedGrowth : ℝ := 2 + Real.sqrt 26

private theorem optimizedGrowth_sq : optimizedGrowth ^ 2 = 4 * optimizedGrowth + 22 := by
  unfold optimizedGrowth
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (26 : ℝ))]

/-- With constant overhead bounded by `overhead`, the optimized recurrence
has an exponential bound in its dyadic level with base `optimizedGrowth`. -/
theorem optimized_dyadic_depth_bound (depth : ℕ → ℝ) (budget overhead : ℝ)
    (recurrence : ∀ k, depth (k + 2) ≤ 4 * depth (k + 1) + 22 * depth k + overhead)
    (baseZero : depth 0 + overhead / 25 ≤ budget)
    (baseOne : depth 1 + overhead / 25 ≤ budget * optimizedGrowth) (k : ℕ) :
    depth k + overhead / 25 ≤ budget * optimizedGrowth ^ k := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · simpa using baseZero
  · simpa using baseOne
  · intro i atI atNext
    calc
      _ ≤ 4 * (depth (i + 1) + overhead / 25) + 22 * (depth i + overhead / 25) := by
        linarith [recurrence i]
      _ ≤ 4 * (budget * optimizedGrowth ^ (i + 1)) + 22 * (budget * optimizedGrowth ^ i) := by
        exact add_le_add (mul_le_mul_of_nonneg_left atNext (by norm_num))
          (mul_le_mul_of_nonneg_left atI (by norm_num))
      _ = budget * optimizedGrowth ^ (i + 2) := by
        rw [pow_succ optimizedGrowth i, pow_add optimizedGrowth i 2, optimizedGrowth_sq]
        ring

end QatlibQuantumCircuits.MultiCtrlDepth24
