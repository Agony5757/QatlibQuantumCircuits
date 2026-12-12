module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # The refreshed-bath spin-boson benchmark

Gandhari and Gullans, arXiv:2502.14702v1, Appendix A, Eqs. (12)–(13).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpinBosonRb25

open scoped BigOperators

/-- In one refreshed interaction the equal histories contribute halves and the
two cross histories contribute the real bath overlap. -/
noncomputable def historyWeight (overlap : ℝ) (p q : Fin 2) : ℝ :=
  if p = q then 1 / 2 else overlap

/-- The first-step reduction of the history sum in Eq. (12). -/
theorem history_weight_sum (overlap : ℝ) :
    (∑ p : Fin 2, ∑ q : Fin 2, historyWeight overlap p q) = 1 + 2 * overlap := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  norm_num [historyWeight, Finset.sum_insert]
  ring

/-- Eq. (13)'s one-step factor controls the refreshed-bath survival at consecutive depths. -/
theorem refreshed_survival_step (overlap : ℝ) (depth : ℕ) :
    (1 / 2 + (1 / 2 : ℝ) * ((1 + 2 * overlap) / 3) ^ (depth + 1)) - 1 / 2 =
      ((1 + 2 * overlap) / 3) *
        ((1 / 2 + (1 / 2 : ℝ) * ((1 + 2 * overlap) / 3) ^ depth) - 1 / 2) := by
  rw [pow_succ]
  ring

/-- A real overlap at least minus one and strictly below one gives a
per-step contraction in absolute value. -/
theorem refreshed_factor_abs_lt_one {overlap : ℝ} (hl : -1 ≤ overlap) (hu : overlap < 1) :
    |(1 + 2 * overlap) / 3| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

end QatlibQuantumCircuits.SpinBosonRb25
