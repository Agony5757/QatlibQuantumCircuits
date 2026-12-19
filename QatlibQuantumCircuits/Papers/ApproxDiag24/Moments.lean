module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Omitted

/-!
# Fourier coefficients of the sine and cosine of a partial phase

Adjoining a parity rotates pairs of real coefficients. The indices shift
by XOR. These shifts detect correlations missed by adding importance scores.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Moments

open Real

variable {V : Type*} [Fintype V] [DecidableEq V]

def C (f : Angles V) := coefficients (cos ∘ f)
def S (f : Angles V) := coefficients (sin ∘ f)

def add (f : Angles V) (s : Mask V) (u : ℝ) : Angles V := fun x => f x + u * chi s x

theorem c_eq (f : Angles V) (t : Mask V) :
    C f t = (∑ x, cos (f x) * chi t x) / Fintype.card (Mask V) := by
  simp only [C,coefficients,series,Function.comp_apply,chi_comm t]

theorem s_eq (f : Angles V) (t : Mask V) :
    S f t = (∑ x, sin (f x) * chi t x) / Fintype.card (Mask V) := by
  simp only [S,coefficients,series,Function.comp_apply,chi_comm t]

theorem c_zero (t : Mask V) : C 0 t = if t = 0 then 1 else 0 := by
  rw [c_eq]
  simp only [Pi.zero_apply,cos_zero,one_mul]
  split
  · subst t
    simp
  · rename_i h
    rw [balanced h,zero_div]

theorem s_zero (t : Mask V) : S 0 t = 0 := by simp [s_eq]

theorem c_add (f : Angles V) (s t : Mask V) (u : ℝ) :
    C (add f s u) t = C f t * cos u - S f (t+s) * sin u := by
  rw [c_eq,c_eq,s_eq,div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [add_chi,add,cos_add]
  rcases chi_cases s x with h|h <;> simp [h] <;> ring

theorem s_add (f : Angles V) (s t : Mask V) (u : ℝ) :
    S (add f s u) t = S f t * cos u + C f (t+s) * sin u := by
  rw [s_eq,s_eq,c_eq,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [add_chi,add,sin_add]
  rcases chi_cases s x with h|h <;> simp [h] <;> ring

theorem correlation (a : Angles V) (R : Finset (Mask V)) :
    loss a R ^ 2 = (1 - C (series (restrict a Rᶜ)) 0)/2 := by
  have hn : (Fintype.card (Mask V) : ℝ) ≠ 0 := by rw [mask_card]; positivity
  rw [loss_cos,c_eq]
  simp only [chi_zero,mul_one]
  field_simp

end QatlibQuantumCircuits.ApproxDiag24.Moments
