module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Importance
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three explicit lower bounds on the half-chord
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open Real

theorem central_sine {x : ℝ} (h : |x| ≤ π) : x^2/16 ≤ sin (x/2)^2 := by
  have hi := mul_le_sin (show 0 ≤ |x|/2 by positivity) (by linarith)
  have ht : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have hl : |x|/4 ≤ importance x := by
    rw [principal h]
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg x)]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow,sq_abs,importance,sq_abs] at hs
  norm_num at hs
  exact hs

theorem broad_sine {x : ℝ} (h : |x| ≤ 5) : x^2/400 ≤ sin (x/2)^2 := by
  by_cases h' : |x| ≤ π
  · linarith [central_sine h',sq_nonneg x]
  have hp := pi_gt_three
  have hi := mul_le_sin (show 0 ≤ π-|x|/2 by linarith) (by linarith)
  rw [sin_pi_sub] at hi
  have ht : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have hl : |x|/20 ≤ importance x := by
    rw [← importance_abs,importance]
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ π - |x|/2 by linarith)]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow,sq_abs,importance,sq_abs] at hs
  norm_num at hs
  exact hs

theorem narrow_sine {x : ℝ} (h : x^2 ≤ 1/4) : 6/25 * x^2 ≤ sin (x/2)^2 := by
  have ha : |x|^2 ≤ 1/4 := by rwa [sq_abs]
  have hb := sin_ge_sub_cube (show 0 ≤ |x|/2 by positivity)
  have h1 : 49/100 * |x| ≤ importance x := by
    rw [← importance_abs,importance]
    apply le_trans _ (le_abs_self _)
    nlinarith [abs_nonneg x,mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  have hs := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,sq_abs,importance,sq_abs] at hs
  linarith [sq_nonneg x]

end QatlibQuantumCircuits.ApproxDiag24
