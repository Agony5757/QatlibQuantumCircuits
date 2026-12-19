module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Angle scaling and the midpoint of the logistic score

Both the cutoff and the tested importance must be in the same units.
Positive slope preserves ordering. Amplification at the midpoint needs
a stronger slope condition.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Real

def logistic (γ c x : ℝ) := (1 + exp (-(x-c)*γ))⁻¹

theorem logistic_range (γ c x : ℝ) : 0 < logistic γ c x ∧ logistic γ c x < 1 := by
  unfold logistic
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ (by linarith [exp_pos (-(x-c)*γ)])⟩

@[simp] theorem midpoint (γ c : ℝ) : logistic γ c c = 1/2 := by
  norm_num [logistic]

theorem logistic_strict {γ : ℝ} (h : 0 < γ) (c : ℝ) : StrictMono (logistic γ c) := by
  intro x y hxy
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  exact add_lt_add_right (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (by linarith) h)) 1

theorem threshold {γ : ℝ} (h : 0 < γ) (c x : ℝ) :
    1/2 < logistic γ c x ↔ c < x := by
  rw [← midpoint γ c,(logistic_strict h c).lt_iff_lt]

theorem flat (c x : ℝ) : logistic 0 c x = 1/2 := by norm_num [logistic]

theorem scale {m : ℝ} (h : 0 < m) (x y : ℝ) :
    |x| / m < |y| / m ↔ |x| < |y| := div_lt_div_iff_of_pos_right h

theorem midpoint_slope (γ c : ℝ) : HasDerivAt (logistic γ c) (γ/4) c := by
  have h := ((((hasDerivAt_id' c).sub_const c).neg.mul_const γ).exp.const_add 1).inv
    (by positivity : 1 + exp (-(c-c)*γ) ≠ 0)
  convert h using 1
  · rfl
  · norm_num

theorem amplified (γ c : ℝ) : 1 < deriv (logistic γ c) c ↔ 4 < γ := by
  rw [(midpoint_slope γ c).deriv]
  constructor <;> intro h <;> linarith

/-- The raw signed cutoff and a cutoff in normalized magnitude need not
classify the same row as active, even for positive adjustments. -/
theorem mixed_units {γ : ℝ} (h : 0 < γ) :
    1/2 < logistic γ (-2) (|(-1:ℝ)| / 4) ∧
      ¬ 1/2 < logistic γ (|(-2:ℝ)| / 4) (|(-1:ℝ)| / 4) := by
  rw [threshold h,threshold h]
  norm_num

end QatlibQuantumCircuits.ApproxDiag24
