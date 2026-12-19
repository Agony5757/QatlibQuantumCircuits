module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.SizeBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A continuous range of precisions for finite alphabets
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.Grid

open Real

theorem precision_index {ε : ℝ} (he : 0 < ε) (hh : ε ≤ 1/512) :
    ∃ k : ℕ, 4 ≤ k ∧ ε ≤ 1/(2:ℝ)^(k+5) ∧ (log (1/ε) / log 2) < k+6 := by
  let l := (log (1/ε) / log 2)
  have hp : (1:ℝ) < 2 := by norm_num
  have h9 : 9 ≤ l := by
    have h : (2:ℝ)^9 ≤ 1/ε := by rw [le_div_iff₀ he]; norm_num; linarith
    have hx := log_le_log (by positivity) h
    rw [log_pow] at hx
    exact (le_div_iff₀ (log_pos hp)).mpr (by simpa using hx)
  let m := ⌊l⌋₊
  have hm : 9 ≤ m := Nat.le_floor (by simpa using h9)
  let k := m - 5
  have hk : k+5=m := by unfold k; omega
  refine ⟨k,by omega,?_,?_⟩
  · rw [hk]
    have h : log ((2:ℝ)^m) ≤ log (1/ε) := by
      rw [log_pow,← le_div_iff₀ (log_pos hp)]
      exact Nat.floor_le (by linarith : 0 ≤ l)
    have ha := (log_le_log_iff (by positivity) (by positivity)).mp h
    rwa [le_div_iff₀ he,mul_comm,← le_div_iff₀ (by positivity : 0 < (2:ℝ)^m)] at ha
  · have hg : l < (m:ℝ)+1 := Nat.lt_floor_add_one l
    rw [← hk,Nat.cast_add,Nat.cast_ofNat] at hg
    change l < _
    linarith

theorem precision_bound {A : Type*} [Fintype A] {n L : ℕ}
    {D : (Fin L → Option A) → Mask (Fin n) → ℂ} (ha : Fintype.card A + 1 ≤ 2^n)
    {ε : ℝ} (he : 0 < ε) (hh : ε ≤ 1/512) (hc : Covers D ε) :
    (2:ℝ)^n * (log (1/ε) / log 2) ≤ 5*n*L := by
  obtain ⟨k,hk,hs,hl⟩ := precision_index he hh
  have hw : Fintype.card (Fin L → Option A) ≤ 2^(n*L) := by
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left ha L
  have hm : (k:ℝ)*2^n ≤ 2*((n:ℝ)*L) := by exact_mod_cast finite_size he hk hs hw hc
  have hg : (log (1/ε) / log 2) ≤ 5/2*(k:ℝ) := by
    have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^n)]

end QatlibQuantumCircuits.ApproxDiag24.Grid
