module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Importance

/-!
# Arbitrary subsets and a quadratic error certificate
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {V : Type*} [Fintype V] [DecidableEq V]

def restrict (a : Angles V) (S : Finset (Mask V)) : Angles V :=
  fun s => if s ∈ S then a s else 0

theorem selected (a : Angles V) (S : Finset (Mask V)) (x : Mask V) :
    series (restrict a S) x = ∑ s ∈ S, a s * chi s x := by
  simp [series,restrict,ite_mul]

theorem selected_product (a : Angles V) (S : Finset (Mask V)) (x : Mask V) :
    diag (restrict a S) x = ∏ s ∈ S, phase (a s * chi s x) := by
  rw [diag,Function.comp_apply,selected,phase_sum]

theorem deleted (a : Angles V) (S : Finset (Mask V)) :
    a - restrict a S = restrict a Sᶜ := by
  funext i
  by_cases hi : i ∈ S <;> simp [restrict,hi]

def energy (a : Angles V) (S : Finset (Mask V)) := ∑ s ∈ S, (a s)^2

theorem retained_energy (a : Angles V) (S : Finset (Mask V)) :
    ∑ i, (restrict a S i)^2 = energy a S := by
  simp [energy,restrict,ite_pow]

theorem deleted_energy (a : Angles V) (S : Finset (Mask V)) :
    (∑ x, (series a x - series (restrict a S) x)^2) / Fintype.card (Mask V) = energy a Sᶜ := by
  have hn : (Fintype.card (Mask V) : ℝ) ≠ 0 := by rw [mask_card]; positivity
  simp_rw [← series_sub,deleted]
  rw [parseval,retained_energy,mul_comm,mul_div_cancel_right₀ _ hn]

def loss (a : Angles V) (S : Finset (Mask V)) := error (diag a) (diag (restrict a S))

theorem loss_sq (a : Angles V) (S : Finset (Mask V)) :
    loss a S ^ 2 =
      (∑ x, Real.sin ((∑ s ∈ Sᶜ, a s * chi s x)/2)^2) / Fintype.card (Mask V) := by
  simp only [loss,squared,deleted,selected]

theorem loss_cos (a : Angles V) (S : Finset (Mask V)) :
    loss a S ^ 2 =
      ((Fintype.card (Mask V) : ℝ) - ∑ x, Real.cos (series (restrict a Sᶜ) x)) / 2 /
        Fintype.card (Mask V) := by
  rw [loss,sq_error,meanSq,diag,diag,cosine_sum]
  simp_rw [← series_sub,deleted]

theorem loss_bound (a : Angles V) (S : Finset (Mask V)) :
    loss a S ^ 2 ≤ energy a Sᶜ / 4 := by
  rw [← deleted_energy a S,loss,squared,div_right_comm _ (Fintype.card (Mask V) : ℝ) 4]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [series_sub]
  exact Real.sin_sq_le_sq.trans_eq (by ring)

theorem target_bound (f : Angles V) (S : Finset (Mask V)) :
    error (phase ∘ f) (diag (restrict (coefficients f) S)) ≤
      Real.sqrt (energy (coefficients f) Sᶜ) / 2 := by
  have h := loss_bound (coefficients f) S
  rw [loss,correct_diag] at h
  have hn : 0 ≤ energy (coefficients f) Sᶜ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (energy (coefficients f) Sᶜ)]

end QatlibQuantumCircuits.ApproxDiag24
