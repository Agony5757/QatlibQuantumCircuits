module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Distance
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Spectrum

/-!
# Exact chord errors and phases in radians
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open scoped Real

def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * a)

@[simp] theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_ofReal_mul_I]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_real (a : ℝ) : (phase a).re = Real.cos a := by
  simp [phase,Complex.exp_re]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem chord (a b : ℝ) :
    ‖phase a - phase b‖ / 2 = |Real.sin ((a-b)/2)| := by
  have he : phase a - phase b = phase b * (phase (a-b) - 1) := by
    rw [mul_sub,mul_one,← phase_add,add_sub_cancel]
  rw [he,norm_mul,phase_norm,one_mul,phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem chord_sq (a b : ℝ) : (‖phase a - phase b‖ / 2)^2 = (1 - Real.cos (a-b))/2 := by
  rw [chord,sq_abs,← show 2*((a-b)/2) = a-b by ring, Real.cos_two_mul_eq_one_sub]
  ring_nf

variable {ι : Type*} [Fintype ι]

theorem chord_sum (a b : ι → ℝ) :
    diagonalErrorSq (phase ∘ a) (phase ∘ b) = ∑ i, Real.sin ((a i-b i)/2)^2 := by
  simp only [diagonalErrorSq,Function.comp_apply,chord,sq_abs]

theorem cosine_sum (a b : ι → ℝ) :
    diagonalErrorSq (phase ∘ a) (phase ∘ b) =
      ((Fintype.card ι : ℝ) - ∑ i, Real.cos (a i-b i))/2 := by
  simp only [diagonalErrorSq,Function.comp_apply,chord_sq]
  simp only [div_eq_mul_inv,
    ← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

theorem phase_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,phase_add,ih,Finset.prod_insert hi]

variable {V : Type*} [Fintype V] [DecidableEq V]

def diag (a : Angles V) := phase ∘ series a

theorem factor (a : Angles V) (x : Mask V) :
    diag a x = ∏ s, phase (a s * chi s x) := phase_sum _ _

theorem correct_diag (f : Angles V) : diag (coefficients f) = phase ∘ f := by
  rw [diag,inversion]

theorem unit_diag (a : Angles V) : UnitEntries (diag a) := fun _ => phase_norm _

theorem squared (a b : Angles V) :
    error (diag a) (diag b) ^ 2 =
      (∑ x, Real.sin (series (a-b) x / 2)^2) / Fintype.card (Mask V) := by
  simp only [sq_error,meanSq,diag,chord_sum,series_sub]

end QatlibQuantumCircuits.ApproxDiag24
