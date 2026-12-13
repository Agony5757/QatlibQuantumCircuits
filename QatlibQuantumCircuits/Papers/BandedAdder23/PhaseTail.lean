module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Geometric tail of omitted phase rotations

arXiv:2310.11514v3, banded addition and its geometric-series estimate.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.BandedAdder23

/-- The unweighted phase factors beyond the kept band. -/
noncomputable def tailWeights (ratio : ℝ) (band omitted : ℕ) : ℝ :=
  ∑ i ∈ Finset.range omitted, ratio ^ (band + 1 + i)

/-- The total weight of a finite omitted band has the exact
geometric-series expression, even when the ratio equals one. -/
theorem tail_identity (ratio : ℝ) (band omitted : ℕ) :
    (1 - ratio) * tailWeights ratio band omitted =
      ratio ^ (band + 1) * (1 - ratio ^ omitted) := by
  induction omitted with
  | zero => simp [tailWeights]
  | succ m ih =>
    unfold tailWeights at *
    rw [Finset.sum_range_succ, mul_add, ih, pow_add ratio (band + 1), pow_succ ratio m]
    ring

/-- For a nonnegative ratio below one, retaining more phase
positions gives the geometric upper envelope of the omitted weight. -/
theorem tail_le (ratio : ℝ) (band omitted : ℕ) (h₀ : 0 ≤ ratio) (h₁ : ratio < 1) :
    tailWeights ratio band omitted ≤ ratio ^ (band + 1) / (1 - ratio) := by
  have hden : 0 < 1 - ratio := sub_pos.mpr h₁
  apply (le_div_iff₀ hden).2
  rw [mul_comm, tail_identity]
  have hratio : 0 ≤ ratio ^ (band + 1) := by positivity
  apply mul_le_of_le_one_right hratio
  linarith [pow_nonneg h₀ omitted]

end QatlibQuantumCircuits.BandedAdder23
