module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Covering
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Exact

/-!
# Precision-dependent lower bounds and their model assumptions

A slot includes its gate, wire indices and any encoded parameter. With
at most 2ᵇ choices per slot, the counting bound applies to padded words
of length L. Arbitrary exact rotations form a different gate model.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Grid

open Qatlib.Foundations.QueryWordCore.Circuit

theorem separation_scale {k : ℕ} {ε : ℝ} (h : ε ≤ 1 / (2:ℝ)^(k+5)) :
    4*ε < 1/(4*(↑((2:ℕ)^k):ℝ)) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)) ?_
  field_simp
  norm_num

theorem finite_size {W : Type*} [Fintype W] {n k b L : ℕ}
    {D : W → Mask (Fin n) → ℂ} {ε : ℝ} (he : 0 < ε) (hk : 4 ≤ k)
    (h : ε ≤ 1 / (2:ℝ)^(k+5)) (hw : Fintype.card W ≤ 2^(b*L)) (hc : Covers D ε) :
    k*2^n ≤ 2*(b*L) := by
  have hq := cover_count he (show 0 < (2:ℕ)^k by positivity) (separation_scale h) hc
  rw [full_width] at hq
  exact exponent hk (hq.trans (Nat.mul_le_mul_right _ hw))

/-- The word alphabet is finite, with one further symbol for padding.
For precision ε = 2 to the power −(k+5), the bound is linear in k. -/
theorem alphabet_size {A : Type*} [Fintype A] {n k L : ℕ}
    {D : (Fin L → Option A) → Mask (Fin n) → ℂ} (ha : Fintype.card A + 1 ≤ 2^n) (hk : 4 ≤ k)
    (hc : Covers D (1 / (2:ℝ)^(k+5))) :
    (k+5)*2^n ≤ 5*n*L := by
  have hw : Fintype.card (Fin L → Option A) ≤ 2^(n*L) := by
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left ha L
  have ht := finite_size (by positivity) hk le_rfl hw hc
  have hh := Nat.mul_le_mul_right (2^n) hk
  nlinarith

/-- No two-variable worst-case lower bound of this form holds with exact
real rotations. The same synthesis witnesses every positive precision. -/
theorem continuous_failure :
    ¬ ∃ B N K : ℕ, ∀ n ≥ N, ∀ k ≥ K, ∃ f : Angles (Fin n),
      ∀ S w, Built S w → error (phase ∘ f) (diag (restrict (coefficients f) S)) ≤
        1 / (2:ℝ)^(k+5) → (k+5)*2^n ≤ B*n*GateCount (circuit (coefficients f) S w) := by
  rintro ⟨B,N,K,h⟩
  let n := N + 1
  let k := K + 2*(B*n)
  obtain ⟨f,hf⟩ := h n (Nat.le_succ _) k (Nat.le_add_right ..)
  obtain ⟨w,_,hb,he⟩ := exact_synthesis n
  have hz := hf _ w hb (by rw [full_spectrum,correct_diag,(error_eq_zero ..).mpr rfl]; positivity)
  rw [(he f).2.2.1] at hz
  have h1 := Nat.mul_le_mul_left (B*n) (show (2^n-2)+2^n ≤ 2*2^n by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right (show 2*(B*n) < k+5 by unfold k; omega)
    (show 0 < 2^n by positivity)
  nlinarith

end QatlibQuantumCircuits.ApproxDiag24.Grid
