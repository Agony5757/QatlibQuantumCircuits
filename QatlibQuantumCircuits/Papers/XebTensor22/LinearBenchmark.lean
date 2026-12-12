module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Exact aggregation of the linear cross-entropy benchmark

Kalachev, Panteleev and Yung, arXiv:2108.05665v2, Eq. (1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.XebTensor22

/-- The linear benchmark on a finite measurement record of theoretical probabilities. -/
noncomputable def linearXeb {Label : Type*} (dimension : ℝ) (probability : Label → ℝ)
    (samples : List Label) : ℝ :=
  dimension * (samples.map probability).sum / samples.length - 1

/-- Multiplying the shifted benchmark by the number of observations gives the raw score sum. -/
theorem shifted_xeb_sum {Label : Type*} (dimension : ℝ) (probability : Label → ℝ)
    (samples : List Label) (nonempty : samples ≠ []) :
    (samples.length : ℝ) * (linearXeb dimension probability samples + 1) =
      dimension * (samples.map probability).sum := by
  have h : (samples.length : ℝ) ≠ 0 := by
    exact_mod_cast (fun e => nonempty (List.length_eq_zero_iff.mp e) : samples.length ≠ 0)
  unfold linearXeb
  rw [sub_add_cancel, mul_div_cancel₀]
  exact h

/-- Disjoint records can be scored separately and recombined with weights given by their
numbers of observations. -/
theorem append_shifted_xeb {Label : Type*} (dimension : ℝ) (probability : Label → ℝ)
    (left right : List Label) (hl : left ≠ []) (hr : right ≠ []) :
    ((left ++ right).length : ℝ) * (linearXeb dimension probability (left ++ right) + 1) =
      (left.length : ℝ) * (linearXeb dimension probability left + 1) +
      (right.length : ℝ) * (linearXeb dimension probability right + 1) := by
  have full : left ++ right ≠ [] := fun h => hl (List.append_eq_nil_iff.mp h).1
  rw [shifted_xeb_sum dimension probability _ full, shifted_xeb_sum dimension probability _ hl,
    shifted_xeb_sum dimension probability _ hr]
  simp [List.map_append, List.sum_append, mul_add]

end QatlibQuantumCircuits.XebTensor22
