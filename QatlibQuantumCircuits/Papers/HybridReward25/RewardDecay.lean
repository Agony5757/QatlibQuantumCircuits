module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Discounted terminal reward

Giordano, Sen and Martin-Delgado, arXiv:2507.16641v3, §3.3, Eqs. (9)–(10).
The displayed values use a terminal reward of 10,000 and a discount of one half.
-/

@[expose] public section

namespace QatlibQuantumCircuits.HybridReward25

/-- The discounted contribution of the terminal reward (steps) actions away. -/
noncomputable def futureReward (steps : ℕ) : ℝ :=
  10000 * (1 / 2 : ℝ) ^ steps

/-- Each additional step strictly lowers the contribution of the terminal reward. -/
theorem futureReward_strictAnti : StrictAnti futureReward := by
  intro fewer more h
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h) (by norm_num)

private theorem lt_penalty_iff (penalty : ℝ) (before steps : ℕ)
    (atBefore : penalty ≤ futureReward before)
    (atAfter : futureReward (before + 1) < penalty) :
    futureReward steps < penalty ↔ before + 1 ≤ steps := by
  constructor
  · intro h
    by_contra! tooEarly
    exact (not_lt_of_ge (atBefore.trans
      (futureReward_strictAnti.antitone (Nat.le_of_lt_succ tooEarly)))) h
  · intro h
    exact lt_of_le_of_lt (futureReward_strictAnti.antitone h) atAfter

/-- The discounted reward first falls below a penalty of ten at step ten. -/
theorem futureReward_lt_ten_iff (steps : ℕ) :
    futureReward steps < 10 ↔ 10 ≤ steps :=
  lt_penalty_iff 10 9 steps (by norm_num [futureReward]) (by norm_num [futureReward])

/-- The discounted reward first falls below a penalty of one at step fourteen. -/
theorem futureReward_lt_one_iff (steps : ℕ) :
    futureReward steps < 1 ↔ 14 ≤ steps :=
  lt_penalty_iff 1 13 steps (by norm_num [futureReward]) (by norm_num [futureReward])

end QatlibQuantumCircuits.HybridReward25
