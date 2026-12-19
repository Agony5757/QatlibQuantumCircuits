module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.FiveWireRank

/-!
# A rational sine approximation on the range of Table 1

The complex exponential remainder at order twelve certifies a uniform
bound of one millionth for arguments up to 1.4 radians.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FiveWire

open Complex

def poly (x : ℚ) :=
  x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800

set_option maxHeartbeats 800000 in
theorem partial_im (x : ℚ) :
    (∑ m ∈ Finset.range 12, ((x : ℂ) * Complex.I) ^ m / m.factorial).im = (poly x : ℝ) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,mul_pow]
  have hi (m : ℕ) : ((x:ℂ)^m).im = 0 := by rw [← Complex.ofReal_ratCast,← Complex.ofReal_pow,Complex.ofReal_im]
  have hr (m : ℕ) : ((x:ℂ)^m).re = (x:ℝ)^m := by rw [← Complex.ofReal_ratCast,← Complex.ofReal_pow,Complex.ofReal_re]
  norm_num [poly,Nat.factorial,Complex.I_pow_eq_pow_mod]
  norm_num [hi,hr,Complex.I_pow_three,Complex.I_sq]
  ring

theorem approximate (x : ℚ) (h : |(x:ℝ)| ≤ 7/5) :
    |Real.sin (x:ℝ) - (poly x:ℝ)| ≤ 1/1000000 := by
  let z := (x:ℂ) * Complex.I
  have hz : ‖z‖ = |(x:ℝ)| := by simp [z]
  have hb := Complex.exp_bound' (n := 12) (x := z) (by rw [hz]; norm_num; linarith)
  have ht := (Complex.abs_im_le_norm _).trans hb
  have hi : (Complex.exp z).im = Real.sin (x:ℝ) := by
    simpa [z] using Complex.exp_ofReal_mul_I_im (x:ℝ)
  rw [sub_im,hi,hz] at ht
  change |Real.sin (x:ℝ) - (∑ m ∈ Finset.range 12,
    ((x:ℂ)*Complex.I) ^ m / m.factorial).im| ≤ _ at ht
  rw [partial_im] at ht
  refine ht.trans ?_
  have hq := pow_le_pow_left₀ (abs_nonneg _) h 12
  norm_num [Nat.factorial] at hq ⊢
  linarith

end QatlibQuantumCircuits.ApproxDiag24.FiveWire
