module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Chord

/-!
# The error of omitting one Walsh phase

The coefficient a multiplies the sign character in the exponent.
The corresponding symmetric Z rotation has angle −2a.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open scoped Real

def importance (a : ℝ) := |Real.sin (a/2)|

theorem importance_even (a : ℝ) : importance (-a) = importance a := by
  simp [importance,neg_div]

theorem importance_abs (a : ℝ) : importance |a| = importance a := by
  rcases abs_choice a with h|h
  · rw [h]
  · rw [h,importance_even]

theorem small_error (a : ℝ) : importance a ≤ |a| / 2 := by
  simpa [importance,abs_div] using (Real.abs_sin_le_abs (x := a/2))

theorem principal {a : ℝ} (h : |a| ≤ π) : importance a = Real.sin (|a|/2) := by
  rw [← importance_abs,importance]
  exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))

theorem principal_strict {a b : ℝ} (h : |a| < |b|) (hb : |b| ≤ π) :
    importance a < importance b := by
  rw [principal (h.le.trans hb),principal hb]
  apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [abs_nonneg a,Real.pi_pos]

theorem periodic_failure : |π| < |2*π| ∧ importance (2*π) < importance π := by
  have hp := Real.pi_pos
  simp [importance,abs_of_pos hp,Real.sin_pi_div_two]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem single_sum (a b : Angles V) (s : Mask V) (u : ℝ) (h : a - b = Pi.single s u) :
    diagonalErrorSq (diag a) (diag b) =
      (Fintype.card (Mask V) : ℝ) * importance u ^ 2 := by
  rw [diag,diag,chord_sum]
  calc
    _ = ∑ _ : Mask V, importance u ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← series_sub,h,series_single,importance,sq_abs]
      rcases chi_cases s x with e|e <;> simp [e,neg_div]
    _ = _ := by simp

theorem single (a b : Angles V) (s : Mask V) (u : ℝ) (h : a - b = Pi.single s u) :
    error (diag a) (diag b) = importance u := by
  have hn : (Fintype.card (Mask V) : ℝ) ≠ 0 := by rw [mask_card]; positivity
  rw [error,meanSq,single_sum a b s u h,mul_comm,mul_div_cancel_right₀ _ hn,
    Real.sqrt_sq (show 0 ≤ importance u from abs_nonneg _)]

theorem omit_walsh (a : Angles V) (s : Mask V) :
    error (diag a) (diag (Function.update a s 0)) = importance (a s) := by
  apply single _ _ s
  funext i
  by_cases h : i = s <;> simp [h]

theorem normalized_support {ι : Type*} [Fintype ι] [DecidableEq ι] (active : Finset ι)
    (a : ι → ℂ) (ha : UnitEntries a) (v : ℝ) :
    error a (fun i => a i * (if i ∈ active then phase v else 1)) ^ 2 =
      active.card * importance v ^ 2 / (Fintype.card ι : ℝ) := by
  rw [sq_error,meanSq,omit_one active a ha,norm_sub_rev]
  have he : ‖phase v - 1‖ / 2 = importance v := by simpa [importance] using chord v 0
  rw [he]

end QatlibQuantumCircuits.ApproxDiag24
