module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Required

/-!
# Stability of the signed-product test under diagonal approximation
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset

theorem phase_triangle (a b c d : ℝ) :
    ‖phase (a+b) - phase (c+d)‖ ≤ ‖phase a - phase c‖ + ‖phase b - phase d‖ := by
  rw [phase_add,phase_add]
  have h := norm_sub_le_norm_sub_add_norm_sub (phase a * phase b)
    (phase c * phase b) (phase c * phase d)
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,phase_norm,phase_norm,mul_one,one_mul] at h
  exact h

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem signed_triangle (a b : Angles V) (s : Mask V) (A : Finset (Mask V)) :
    ‖phase (∑ x ∈ A, chi s x * a x) - phase (∑ x ∈ A, chi s x * b x)‖ / 2 ≤
      ∑ x ∈ A, ‖phase (a x) - phase (b x)‖/2 := by
  induction A using Finset.induction with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    have he : ‖phase (chi s i * a i) - phase (chi s i * b i)‖/2 =
        ‖phase (a i) - phase (b i)‖/2 := by
      rw [chord,chord,← mul_sub]
      rcases chi_cases s i with hx|hx <;> simp only [hx,one_mul,neg_one_mul,neg_div,Real.sin_neg,abs_neg]
    apply le_trans (div_le_div_of_nonneg_right (phase_triangle ..) (by norm_num))
    rw [add_div,he]
    exact add_le_add_right ih _

theorem stable (a b : Angles V) (s : Mask V) :
    ‖phase (signedSum s a) - phase (signedSum s b)‖ / 2 ≤
      Fintype.card (Mask V) * error (phase ∘ a) (phase ∘ b) := by
  apply (signed_triangle a b s univ).trans
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ))
    (fun x => ‖phase (a x) - phase (b x)‖/2)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  refine le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg _) (error_nonneg ..))
  rw [mul_pow,sq_error,meanSq]
  have hn : (Fintype.card (Mask V) : ℝ) ≠ 0 := by rw [mask_card]; positivity
  rw [sq (Fintype.card (Mask V) : ℝ),mul_assoc,mul_div_cancel₀ _ hn]
  exact hc

end QatlibQuantumCircuits.ApproxDiag24
