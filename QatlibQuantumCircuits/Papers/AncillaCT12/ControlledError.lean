module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Error from the controlled approximate phase preparation

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §2.2. The prepared state has
amplitude γ on the zero ancilla state, with the remaining mass in an orthogonal component.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AncillaCT12

/-- The squared output error of the controlled preparation is bounded by
`ε² + 2ε` when its zero-ancilla amplitude approximates the unit target phase
within `ε`. The term `1 - ‖γ‖²` is the orthogonal leakage probability. -/
theorem controlled_error {z γ β : ℂ} {ε : ℝ}
    (hz : ‖z‖ = 1) (hγ : ‖γ‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (hε : ‖z - γ‖ ≤ ε) :
    ‖β * (z - γ)‖ ^ 2 + ‖β‖ ^ 2 * (1 - ‖γ‖ ^ 2) ≤ ε ^ 2 + 2 * ε := by
  have h₀ := norm_nonneg (z - γ)
  have hβ₀ := norm_nonneg β
  have hγ₀ := norm_nonneg γ
  have hγdiff : 1 - ‖γ‖ ≤ ε := by
    have h := norm_sub_norm_le z γ
    rw [hz] at h
    exact h.trans hε
  have hleak₀ : 0 ≤ 1 - ‖γ‖ ^ 2 := by nlinarith
  have hleak : 1 - ‖γ‖ ^ 2 ≤ 2 * ε := by
    calc
      _ = (1 - ‖γ‖) * (1 + ‖γ‖) := by ring
      _ ≤ ε * 2 := mul_le_mul hγdiff (by linarith) (by linarith) (h₀.trans hε)
      _ = _ := by ring
  have hmain : ‖β * (z - γ)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖z - γ‖ := mul_le_mul_of_nonneg_right hβ h₀
      _ ≤ _ := by simpa
  have hβsq : ‖β‖ ^ 2 ≤ 1 := by nlinarith
  have hmainsq : ‖β * (z - γ)‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmain 2
  calc
    _ ≤ ε ^ 2 + 1 * (1 - ‖γ‖ ^ 2) :=
      add_le_add hmainsq (mul_le_mul_of_nonneg_right hβsq hleak₀)
    _ ≤ _ := by linarith

end QatlibQuantumCircuits.AncillaCT12
