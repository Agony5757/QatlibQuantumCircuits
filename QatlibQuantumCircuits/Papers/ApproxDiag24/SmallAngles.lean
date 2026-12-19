module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Selection

/-!
# Reversal inside any positive error window
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FourRows

open Finset Real

variable {u : ℝ}

theorem window (h : 0 < u) (hu : u ≤ 1/20) : loss (data u) greedy ≤ 2*u := by
  have hb : energy (data u) greedyᶜ ≤ 4*(2*u)^2 := by
    calc
      _ ≤ ∑ _ ∈ greedyᶜ, (2*u)^2 := by
        apply sum_le_sum
        exact fun s _ => pow_le_pow_left₀ (magnitude h hu s).1.le (magnitude h hu s).2 2
      _ = _ := by rw [sum_const,show greedyᶜ.card = 4 by decide +kernel]; simp
  nlinarith [loss_bound (data u) greedy]

theorem principal_input (h : 0 < u) (hu : u ≤ 1/20) (t : R) :
    |series (data u) t| ≤ 16*u := by
  calc
    _ ≤ ∑ s, |data u s * chi s t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : R, 2*u := by
      apply sum_le_sum
      intro s _
      have hm := magnitude h hu s
      rw [abs_mul,abs_of_pos hm.1]
      rcases chi_cases s t with e|e <;> simpa [e] using hm.2
    _ = _ := by rw [sum_const,card_univ,mask_card,Fintype.card_fin,nsmul_eq_mul]; norm_num; ring

/-- The competing subsets both keep the constant. Their errors can be
arbitrarily small even when measured before dimension normalization. -/
theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Angles Q, (∀ t, |f t| < π) ∧
      (∀ s, 0 < coefficients f s ∧ coefficients f s < ε) ∧
      Largest (coefficients f) greedy ∧
      (∀ i ∈ greedy, ∀ j ∉ greedy,
        importance (coefficients f j) < importance (coefficients f i)) ∧
      loss (coefficients f) better < loss (coefficients f) greedy ∧
      loss (coefficients f) greedy < ε ∧
      euclidean (phase ∘ f) (diag (restrict (coefficients f) better)) <
        euclidean (phase ∘ f) (diag (restrict (coefficients f) greedy)) ∧
      euclidean (phase ∘ f) (diag (restrict (coefficients f) greedy)) < ε := by
  let t := min (1/20 : ℝ) (ε/8)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/20 := min_le_left _ _
  have he : t ≤ ε/8 := min_le_right _ _
  have h1 := strict_improvement ht hu
  have h2 := window ht hu
  have hc : Fintype.card R = 8 := by rw [mask_card]; rfl
  have h3 (S : Finset R) : euclidean (diag (data t)) (diag (restrict (data t) S)) =
      loss (data t) S * √8 := by
    rw [loss,normalized,hc]
    norm_num
  refine ⟨series (data t),fun x => ?_,?_⟩
  · linarith [principal_input ht hu x,Real.two_le_pi]
  rw [recover]
  refine ⟨fun s => ⟨(magnitude ht hu s).1,by linarith [(magnitude ht hu s).2]⟩,
    top ht hu,precise_rank ht hu,h1,by linarith,?_,?_⟩
  · exact (h3 better).trans_lt ((mul_lt_mul_of_pos_right h1 (by positivity : 0 < √8)).trans_eq
      (h3 greedy).symm)
  · apply (h3 greedy).trans_lt
    have hr : √8 < 3 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)]
    exact (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)).trans_lt (by nlinarith)

end QatlibQuantumCircuits.ApproxDiag24.FourRows
