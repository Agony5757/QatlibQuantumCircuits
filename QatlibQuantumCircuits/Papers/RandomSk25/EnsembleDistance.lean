module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Module.BigOperators

/-! # Distance of an averaged Bloch vector

The randomized compilation study arXiv:2503.14788v2, §III.A,
defines an ensemble Bloch vector by averaging individual outputs.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.RandomSk25

/-- The norm error of a convex average is at most the corresponding mean of
the errors. The Bloch-vector case uses the Euclidean norm. -/
theorem convex_average_error {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight : ι → ℝ) (members : ι → E) (target : E) (nonnegative : ∀ i, 0 ≤ weight i)
    (normalized : ∑ i, weight i = 1) :
    ‖(∑ i, weight i • members i) - target‖ ≤ ∑ i, weight i * ‖members i - target‖ := by
  have center : (∑ i, weight i • (members i - target)) =
      (∑ i, weight i • members i) - target := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, normalized, one_smul]
  rw [← center]
  calc
    _ ≤ ∑ i, ‖weight i • (members i - target)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nonnegative _)]

end QatlibQuantumCircuits.RandomSk25
