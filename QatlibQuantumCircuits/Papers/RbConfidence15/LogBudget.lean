module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Converting the confidence bound into a real logarithmic budget

Wallman and Flammia, arXiv:1404.6025v4, Eqs. (8)–(10).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RbConfidence15

/-- For a positive concentration factor below one, the exact sample condition
for the bound in Eq. (8) is the logarithmic budget in Eq. (10). -/
theorem concentration_budget_iff {factor risk : ℝ} (positive : 0 < factor)
    (belowOne : factor < 1) (riskPositive : 0 < risk) (samples : ℕ) :
    2 * factor ^ samples ≤ risk ↔
      Real.log (2 / risk) / (-Real.log factor) ≤ (samples : ℝ) := by
  have lhsPositive : 0 < 2 * factor ^ samples := mul_pos (by norm_num) (pow_pos positive _)
  rw [← Real.log_le_log_iff lhsPositive riskPositive, Real.log_mul (by norm_num) (pow_ne_zero _ positive.ne'),
    Real.log_pow, Real.log_div (by norm_num) riskPositive.ne',
    div_le_iff₀ (neg_pos.mpr (Real.log_neg positive belowOne))]
  constructor <;> intro h <;> linarith

end QatlibQuantumCircuits.RbConfidence15
