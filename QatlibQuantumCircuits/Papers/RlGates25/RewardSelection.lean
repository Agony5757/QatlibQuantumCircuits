module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.Basic.Real.Basic

/-! # Gate-reward normalization and best-so-far selection

Riu, Nogué, Vilaplana, Garcia-Saez and Estarellas, arXiv:2312.11597v4, §3.3.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RlGates25

/-- The least gate count among the initial circuit and the circuits visited so far. -/
def incumbent (initial : ℕ) (visited : List ℕ) : ℕ := visited.foldl min initial

/-- Retaining the best circuit throughout an episode gives a count no larger than its
initial or any visited circuit. -/
theorem incumbent_le_seen (initial : ℕ) (visited : List ℕ) (cost : ℕ)
    (seen : cost ∈ initial :: visited) : incumbent initial visited ≤ cost := by
  induction visited generalizing initial cost with
  | nil =>
    have same : cost = initial := by simpa using seen
    simp [incumbent, same]
  | cons head tail ih =>
    change incumbent (min initial head) tail ≤ cost
    have lower : incumbent (min initial head) tail ≤ min initial head :=
      ih (min initial head) (min initial head) (List.mem_cons_self ..)
    rcases List.mem_cons.mp seen with heq | rest
    · rw [heq]
      exact lower.trans (min_le_left ..)
    · rcases List.mem_cons.mp rest with heq | rest
      · rw [heq]
        exact lower.trans (min_le_right ..)
      · exact ih (min initial head) cost (List.mem_cons_of_mem _ rest)

/-- At a fixed source circuit, positive reward normalization favors exactly the lower
candidate gate count. -/
theorem normalized_reward_order (before after₁ after₂ factor : ℝ) (h : 0 < factor) :
    (before - after₂) / factor ≤ (before - after₁) / factor ↔ after₁ ≤ after₂ := by
  rw [div_le_div_iff_of_pos_right h, sub_le_sub_iff_left]

end QatlibQuantumCircuits.RlGates25
