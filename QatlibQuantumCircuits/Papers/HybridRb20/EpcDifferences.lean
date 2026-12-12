module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Exact differences of the one-qubit benchmarking fit

Ferraro and De Michielis, arXiv:2011.01585v1, Results, Figure 1 and the EPC formula.
-/

@[expose] public section

namespace QatlibQuantumCircuits.HybridRb20

/-- The survival curve of the one-mode randomized benchmarking fit. -/
noncomputable def survival (offset amplitude decay : ℝ) (m : ℕ) : ℝ :=
  offset + amplitude * decay ^ m

/-- Consecutive differences of the ideal fit eliminate the offset and have ratio
equal to the reference decay factor. -/
theorem survival_difference_step (offset amplitude decay : ℝ) (m : ℕ) :
    survival offset amplitude decay (m + 2) - survival offset amplitude decay (m + 1) =
      decay * (survival offset amplitude decay (m + 1) - survival offset amplitude decay m) := by
  simp only [survival, show m + 2 = (m + 1) + 1 by rfl, pow_succ]
  ring

/-- Three consecutive exact samples recover the paper's one-qubit EPC whenever
the first difference is nonzero. -/
theorem epc_from_three_samples (offset amplitude decay : ℝ) (m : ℕ)
    (h : survival offset amplitude decay (m + 1) - survival offset amplitude decay m ≠ 0) :
    (1 - (survival offset amplitude decay (m + 2) - survival offset amplitude decay (m + 1)) /
      (survival offset amplitude decay (m + 1) - survival offset amplitude decay m)) / 2 =
    (1 - decay) / 2 := by
  rw [survival_difference_step, mul_div_cancel_right₀ _ h]

end QatlibQuantumCircuits.HybridRb20
