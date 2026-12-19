module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Omitted
public import QatlibQuantumCircuits.Papers.ApproxDiag24.SineBounds

/-!
# A dimension-independent comparison for four small-error omissions

The first bound prevents phase wrapping from hiding large omitted energy.
The resulting energy estimate puts every phase difference inside the
central interval, where the sharper sine bounds apply.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lower_error (a : Angles V) (A : Finset (Mask V)) (c : ℝ)
    (h : ∀ x, c * series (restrict a A) x ^ 2 ≤
      sin (series (restrict a A) x / 2) ^ 2) : c * energy a A ≤ loss a Aᶜ ^ 2 := by
  rw [loss,squared,deleted,compl_compl]
  have hn : (0:ℝ) < Fintype.card (Mask V) := by rw [mask_card]; positivity
  rw [le_div_iff₀ hn]
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← mul_sum,parseval,retained_energy] at hh
  rw [mul_right_comm,mul_assoc]
  exact hh

theorem phase_energy (a : Angles V) (A : Finset (Mask V)) (x : Mask V) :
    series (restrict a A) x ^ 2 ≤ A.card * energy a A := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun s => chi s x) a
  simpa [selected,energy,mul_comm] using h

theorem phase_l1 (a : Angles V) (A : Finset (Mask V)) (x : Mask V) :
    |series (restrict a A) x| ≤ ∑ s ∈ A, |a s| := by
  rw [selected]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => ?_)
  rcases chi_cases s x with h|h <;> simp [h]

theorem four_lower (a : Angles V) {A : Finset (Mask V)} (hc : A.card = 4)
    (ha : ∑ s ∈ A, |a s| ≤ 5) (hl : loss a Aᶜ ^ 2 ≤ 1/625) :
    6/25 * energy a A ≤ loss a Aᶜ ^ 2 := by
  have h₀ (x : Mask V) : series (restrict a A) x ^ 2 ≤ 4 * energy a A :=
    by simpa only [hc,Nat.cast_ofNat] using phase_energy a A x
  have h₁ := lower_error a A (1/400) (fun x => by
    have h := broad_sine ((phase_l1 a A x).trans ha)
    linarith)
  have h₂ := lower_error a A (1/16) (fun x => by
    have hh : |series (restrict a A) x| ≤ π := by
      apply (abs_le.mpr _)
      constructor <;> nlinarith [h₀ x,pi_gt_three]
    linarith [central_sine hh])
  exact lower_error a A (6/25) (fun x => narrow_sine (by linarith [h₀ x]))

end QatlibQuantumCircuits.ApproxDiag24
