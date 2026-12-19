module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.FourRows

/-!
# An explicit strict reversal with arbitrarily small coefficients
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FourRows

open Real

def tilt (u : ℝ) := 2*u - u^4 / 16

variable {u : ℝ}

theorem tilt_bounds (h : 0 < u) (hu : u ≤ 1/20) : u < tilt u ∧ tilt u < 2*u := by
  have hp : u^4 ≤ u := pow_le_of_le_one h.le (by linarith) (by decide : (4:ℕ) ≠ 0)
  unfold tilt
  constructor <;> nlinarith [show 0 < u^4 by positivity]

theorem half_sin {x : ℝ} (h : 0 ≤ x) (hx : x ≤ π / 2) : x/2 ≤ sin x := by
  have hp : (1 : ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hp h]) (mul_le_sin h hx)

theorem reversal (h : 0 < u) (hu : u ≤ 1/20) :
    cos u ^ 3 * cos (tilt u) < cos u ^ 3 * cos (2*u) + sin u ^ 3 * sin (2*u) := by
  have ht : 2*u ≤ π/2 := by linarith [Real.two_le_pi]
  have h1 := half_sin h.le (by linarith)
  have h2 : u ≤ sin (2*u) := by simpa using half_sin (show 0 ≤ 2*u by linarith) ht
  have h3 : (u/2)^3 * u ≤ sin u ^ 3 * sin (2*u) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 h.le (pow_nonneg (by linarith : 0 ≤ sin u) 3)
  have h4 : |cos u ^ 3| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
  have h5 : cos u ^ 3 * (cos (tilt u) - cos (2*u)) ≤ u^4/16 := by
    have ha := abs_cos_sub_cos_le (tilt u) (2*u)
    rw [abs_of_neg (sub_neg.mpr (tilt_bounds h hu).2)] at ha
    calc
      _ ≤ |cos u ^ 3 * (cos (tilt u) - cos (2*u))| := le_abs_self _
      _ ≤ 1 * |cos (tilt u) - cos (2*u)| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      _ ≤ _ := by unfold tilt at ha ⊢; linarith
  nlinarith [show 0 < u^4 by positivity]

end QatlibQuantumCircuits.ApproxDiag24.FourRows
