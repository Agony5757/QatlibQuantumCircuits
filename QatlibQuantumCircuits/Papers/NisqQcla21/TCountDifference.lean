module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! # T-count difference for two out-of-place lookahead adders

arXiv:2106.04758v1, Table I.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NisqQcla21

/-- The former and proposed T-count formulas with explicit width,
Hamming weight and binary logarithm inputs. -/
def earlier (n weight log : ℤ) : ℤ := 35 * n - 21 * weight - 21 * log - 7

/-- Proposed out-of-place resource expression. -/
def proposed (n weight log : ℤ) : ℤ := 25 * n - 14 * weight - 14 * log - 7

/-- The difference of the two displayed T-count expressions. -/
theorem t_count_difference (n weight log : ℤ) :
    earlier n weight log - proposed n weight log = 10 * n - 7 * (weight + log) := by
  unfold earlier proposed
  ring

/-- If the combined weight and logarithm lie between zero and the
width, the formula's savings lie between three and ten gates per bit. -/
theorem t_count_bounds (n weight log : ℤ) (h₀ : 0 ≤ weight + log) (h₁ : weight + log ≤ n) :
    3 * n ≤ earlier n weight log - proposed n weight log ∧
      earlier n weight log - proposed n weight log ≤ 10 * n := by
  rw [t_count_difference]
  omega

end QatlibQuantumCircuits.NisqQcla21
