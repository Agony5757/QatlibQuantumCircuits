module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Continuous optimum for circuit reuse

Chen, Liu and Ma, arXiv:2407.15582v3, Eqs. (8)–(9).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CircuitReuse24

/-- The fixed-budget variance as a function of the continuous reuse count. -/
noncomputable def reuseVariance (α β Y Z budget R : ℝ) : ℝ :=
  (α + β * R) * (Y / R + Z) / budget

/-- The excess variance over a positive balanced reuse count is an explicit square. -/
theorem variance_gap (α β Y Z budget R r : ℝ)
    (hBudget : budget ≠ 0) (hR : R ≠ 0) (hr : r ≠ 0)
    (balance : α * Y = β * Z * r ^ 2) :
    reuseVariance α β Y Z budget R - reuseVariance α β Y Z budget r =
      β * Z * (R - r) ^ 2 / (R * budget) := by
  unfold reuseVariance
  field_simp
  linear_combination (r - R) * balance

/-- With positive cost and variance parameters, the source's square-root
reuse count minimizes the variance among all positive real reuse counts. -/
theorem square_root_minimizes (α β Y Z budget R : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hY : 0 < Y) (hZ : 0 < Z)
    (hBudget : 0 < budget) (hR : 0 < R) :
    reuseVariance α β Y Z budget (Real.sqrt (α * Y / (β * Z))) ≤
      reuseVariance α β Y Z budget R := by
  have hRatio : 0 < α * Y / (β * Z) := by positivity
  let r := Real.sqrt (α * Y / (β * Z))
  have hr : 0 < r := Real.sqrt_pos.2 hRatio
  have balance : α * Y = β * Z * r ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt hRatio.le]
    exact (mul_div_cancel₀ _ (by positivity : β * Z ≠ 0)).symm
  have hgap := variance_gap α β Y Z budget R r hBudget.ne' hR.ne' hr.ne' balance
  have hnonneg : 0 ≤ β * Z * (R - r) ^ 2 / (R * budget) := by positivity
  exact sub_nonneg.mp (hgap.symm ▸ hnonneg)

end QatlibQuantumCircuits.CircuitReuse24
