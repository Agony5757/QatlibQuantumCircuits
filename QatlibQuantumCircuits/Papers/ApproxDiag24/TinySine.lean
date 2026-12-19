module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.LowerError

/-!
# A quadratic interval for individual printed four-term errors
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset Real

theorem fifth_radian {x : ℝ} (h : |x| ≤ 1/5) :
    299/1200 * x^2 ≤ sin (x/2)^2 := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hb := sin_ge_sub_cube (show 0 ≤ |x|/2 by positivity)
  have h₁ : 599/1200 * |x| ≤ importance x := by
    rw [← importance_abs,importance]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  have hs := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow,sq_abs,importance,sq_abs] at hs
  linarith [sq_nonneg x]

theorem tiny_lower {V : Type*} [Fintype V] [DecidableEq V] (a : Angles V)
    (A : Finset (Mask V)) (h : ∑ i ∈ A, |a i| ≤ 1/5) :
    299/1200 * energy a A ≤ loss a Aᶜ ^ 2 :=
  lower_error a A _ (fun x => fifth_radian ((phase_l1 a A x).trans h))

end QatlibQuantumCircuits.ApproxDiag24
