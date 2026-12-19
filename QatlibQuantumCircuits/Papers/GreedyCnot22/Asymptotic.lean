module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.LeadingBound
public import QatlibQuantumCircuits.Papers.GreedyCnot22.PivotedLU
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The worst-case leading coefficient for general operators

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3, pp. 11–12,
and §4.2. For any positive tolerance the same threshold works for every
invertible operator and every pivot score. The final permutation is free
only under the paper's output relabelling convention.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit GraphCnot23
open scoped Matrix

/-- The base-two logarithm in the CNOT bound. -/
noncomputable def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

private theorem logTwo_le (n : ℕ) (hn : 0 < n) :
    logTwo n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have h : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have lt := Real.log_lt_log (by exact_mod_cast hn : (0 : ℝ) < n) h
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at lt
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr lt.le

/-- Two triangular runs suffice with no additional CNOT when the output
permutation may be absorbed by wire relabelling. This integer estimate
is simultaneous in the two inputs to the triangular synthesizer. -/
theorem all_inputs_bound (t : ℕ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Matrix (Fin n) (Fin n) (ZMod 2)), IsUnit A →
      ∀ score : PivotScore n, ∃ σ τ L U ws,
        LUTrace score A n σ τ L U ∧ A = perm (σ.symm.trans τ.symm) * circuitParity ws ∧
        t * (Nat.log 2 n + 1) * ws.length ≤ (t + 1) * n^2 := by
  obtain ⟨N, bound⟩ := leading_bound t ht
  refine ⟨N, ?_⟩
  intro n hn A inv score
  obtain ⟨σ, τ, L, U, tr, eq, lower, upper⟩ := tuned_lu inv score
  have upperT : Lower Uᵀ := ⟨fun i j lt => (upper i i.isLt).2 j lt,
    fun i => (upper i i.isLt).1⟩
  obtain ⟨l, planL⟩ := trace_exists lower
  obtain ⟨u, planU⟩ := trace_exists upperT
  have top : circuitParity ((eliminationWord u).map dual) = U := by
    rw [dual_parity, planU.correct.2, Matrix.transpose_transpose]
  rw [← planL.correct.2, ← top] at eq
  obtain ⟨ws, size, out⟩ := defer_permutations σ τ A _ _ eq
  refine ⟨σ, τ, L, U, ws, tr, out, ?_⟩
  simp only [size, eliminationWord, List.length_map, List.length_reverse]
  rw [Nat.mul_add _ u.length l.length]
  have bl := bound n hn planL
  have bu := bound n hn planU
  rw [Nat.mul_left_comm _ 2] at bl bu
  omega

/-- For every ε > 0, all sufficiently large n admit a synthesis using at
most (1+ε)n²/log₂(n) CNOTs. The returned word implements the original
matrix up to the explicitly supplied final output permutation. -/
theorem asymptotic_synthesis (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ A : Matrix (Fin n) (Fin n) (ZMod 2), IsUnit A →
      ∀ score : PivotScore n, ∃ σ τ L U ws,
        LUTrace score A n σ τ L U ∧ A = perm (σ.symm.trans τ.symm) * circuitParity ws ∧
        (ws.length : ℝ) ≤ (1 + ε) * (n : ℝ)^2 / logTwo n := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let t := m + 1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨N, bound⟩ := all_inputs_bound t ht
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn A inv score
  obtain ⟨hn2, hnN⟩ := max_le_iff.mp hn
  obtain ⟨σ, τ, L, U, ws, tr, eq, cost⟩ := bound n hnN A inv score
  refine ⟨σ, τ, L, U, ws, tr, eq, ?_⟩
  have pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have enough : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have price : (t : ℝ) * (↑(Nat.log 2 n) + 1) * ws.length ≤ (t + 1 : ℝ) * (n : ℝ)^2 := by
    exact_mod_cast cost
  have limit : 1 / (t : ℝ) < ε := by simpa [t] using hm
  have extra := (div_lt_iff₀ pos).mp limit
  have logpos : 0 < logTwo n := div_pos (Real.log_pos enough) (Real.log_pos (by norm_num))
  apply (le_div_iff₀ logpos).mpr
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = (t : ℝ) * logTwo n * ws.length := by ring
    _ ≤ (t : ℝ) * (↑(Nat.log 2 n) + 1) * ws.length :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (logTwo_le n (by omega)) pos.le) (Nat.cast_nonneg _)
    _ ≤ _ := price
    _ ≤ (t * (1 + ε) : ℝ) * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

/-- The strict comparison of the stated subleading terms after Eq. (7)
requires width above two. The common scale may be any positive real. -/
theorem overhead_iff (k scale : ℝ) (hk : 0 < k) (hs : 0 < scale) :
    4 * scale / k < 2 * scale ↔ 2 < k := by
  rw [div_lt_iff₀ hk, show 4 * scale = 2 * scale * 2 by ring]
  exact mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * scale)

/-- At α = 1/2 the strict inequality already holds for n > 16. -/
theorem half_width_threshold {n : ℝ} (hn : 16 < n) :
    2 < (1 / 2 : ℝ) * logTwo n := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2^4)
    (show (2 : ℝ)^4 < n by norm_num; exact hn)
  rw [Real.log_pow] at h
  have e : 4 < logTwo n := (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (by norm_num at h; exact h)
  linarith

end QatlibQuantumCircuits.GreedyCnot22
