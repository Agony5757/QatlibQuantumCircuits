module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Two-population leakage and seepage

Chasseur and Wilhelm, arXiv:1505.00580v2, §§II–III, Eqs. (6) and (14)–(16).
-/

@[expose] public section

namespace QatlibQuantumCircuits.LeakageRb15

/-- The computational population after one two-sector stochastic transition. -/
noncomputable def oneCycle (leak back population : ℝ) : ℝ :=
  (1 - leak) * population + back * (1 - population)

/-- The complementary sector receives the population that leaves the computational sector. -/
theorem population_mass (leak back population : ℝ) :
    oneCycle leak back population + (leak * population + (1 - back) * (1 - population)) = 1 := by
  unfold oneCycle
  ring

/-- The computational population remains a valid probability after one step. -/
theorem one_cycle_probability {leak back population : ℝ}
    (hl : 0 ≤ leak) (hl₁ : leak ≤ 1) (hb : 0 ≤ back) (hb₁ : back ≤ 1)
    (hp : 0 ≤ population) (hp₁ : population ≤ 1) :
    0 ≤ oneCycle leak back population ∧ oneCycle leak back population ≤ 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl₁) hp) (mul_nonneg hb (sub_nonneg.mpr hp₁))
  · have hcomp : 0 ≤ leak * population + (1 - back) * (1 - population) :=
      add_nonneg (mul_nonneg hl hp) (mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr hp₁))
    linarith [population_mass leak back population]

/-- The depth-indexed computational population with fixed transition rates. -/
noncomputable def iterate (leak back start : ℝ) : ℕ → ℝ
  | 0 => start
  | m + 1 => oneCycle leak back (iterate leak back start m)

/-- For nonzero total exchange, the two-sector population is a stationary value
plus a single signed exponential component. -/
theorem population_closed_form (leak back start : ℝ) (h : leak + back ≠ 0) (m : ℕ) :
    iterate leak back start m =
      back / (leak + back) + (1 - leak - back) ^ m * (start - back / (leak + back)) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    have balance : (leak + back) * (back / (leak + back)) = back := by
      field_simp
    rw [iterate, ih, pow_succ]
    unfold oneCycle
    nlinarith only [balance]

end QatlibQuantumCircuits.LeakageRb15
