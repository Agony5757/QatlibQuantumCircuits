module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Characters

/-!
# Walsh inversion and Parseval normalization

All 2ⁿ rows, including the constant term, occur in each transform.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

abbrev Angles (V : Type*) := Mask V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

def series (a : Angles V) (x : Mask V) := ∑ s, a s * chi s x

def coefficients (f : Angles V) (s : Mask V) := series f s / (Fintype.card (Mask V) : ℝ)

theorem coefficient_formula (f : Angles V) (s : Mask V) :
    coefficients f s = (∑ x, f x * chi s x) / (2:ℝ)^Fintype.card V := by
  simp only [coefficients,series,mask_card,Nat.cast_pow,Nat.cast_ofNat,chi_comm _ s]

theorem projection (a : Angles V) (t : Mask V) :
    ∑ x, series a x * chi t x = Fintype.card (Mask V) * a t := by
  simp only [series,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,orthogonal]
  simp [mul_ite,mul_comm]

theorem twice (a : Angles V) (x : Mask V) :
    series (series a) x = Fintype.card (Mask V) * a x := by
  simpa only [series,chi_comm x] using projection a x

theorem recover (a : Angles V) : coefficients (series a) = a := by
  funext s
  have hn : (Fintype.card (Mask V) : ℝ) ≠ 0 := by rw [mask_card]; positivity
  rw [coefficients,twice,mul_comm,mul_div_cancel_right₀ _ hn]

theorem inversion (f : Angles V) : series (coefficients f) = f := by
  funext x
  have hn : (Fintype.card (Mask V) : ℝ) ≠ 0 := by rw [mask_card]; positivity
  unfold series coefficients
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  change series (series f) x / _ = _
  rw [twice,mul_comm,mul_div_cancel_right₀ _ hn]

theorem parseval_bilinear (a b : Angles V) :
    ∑ x, series a x * series b x = (Fintype.card (Mask V) : ℝ) * ∑ s, a s * b s := by
  calc
    _ = ∑ x, ∑ t, b t * (series a x * chi t x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show series b x = ∑ t, b t * chi t x from rfl,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => mul_left_comm _ _ _)
    _ = ∑ t, b t * (Fintype.card (Mask V) * a t) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,projection]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)

theorem parseval (a : Angles V) :
    ∑ x, series a x ^ 2 = (Fintype.card (Mask V) : ℝ) * ∑ s, a s ^ 2 := by
  simpa only [sq] using parseval_bilinear a a

theorem series_sub (a b : Angles V) (x : Mask V) :
    series (a-b) x = series a x - series b x := by simp [series,sub_mul,Finset.sum_sub_distrib]

theorem series_single (s : Mask V) (u : ℝ) (x : Mask V) :
    series (Pi.single s u) x = u * chi s x := by simp [series,Pi.single_apply]

end QatlibQuantumCircuits.ApproxDiag24
