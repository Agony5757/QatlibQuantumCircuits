module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Expected cost with a finite sequence of primary trials and a fallback

Bocharov, Roetteler and Svore, arXiv:1409.3552v2, §III, Lemma 1 and Eq. (2).
The round count here is the number of probabilistic trials before fallback.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Fallback14

/-- Recurrence for the expected cost with per-trial failure probability `q`,
primary trial cost `c` and deterministic fallback cost `f`. -/
def expectedCost (q c f : ℝ) : ℕ → ℝ
  | 0 => f
  | n + 1 => c + q * expectedCost q c f n

/-- The dependence on the last fallback is exactly a geometric correction
to the repeated-trial expectation. -/
theorem expectedCost_closed (q c f : ℝ) (noncertain : q ≠ 1) (n : ℕ) :
    expectedCost q c f n = c / (1 - q) + q ^ n * (f - c / (1 - q)) := by
  have denom : 1 - q ≠ 0 := sub_ne_zero.mpr noncertain.symm
  have fixed : c + q * (c / (1 - q)) = c / (1 - q) := by
    field_simp
    ring
  induction n with
  | zero => simp [expectedCost]
  | succ n ih =>
    rw [expectedCost, ih, pow_succ, mul_add, ← add_assoc, fixed]
    ring

end QatlibQuantumCircuits.Fallback14
