module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-! # One level of amplitude preparation from a probability tree

arXiv:2006.11761v1, probability tables and controlled rotations.
-/

@[expose] public section

namespace QatlibQuantumCircuits.BucketPrepare20

/-- A positive parent mass equals the sum of its two child masses.
Applying the branch amplitude fractions yields exactly the target child
probabilities, including when one of them is zero. -/
theorem child_probability_split (left right : ℝ)
    (hl : 0 ≤ left) (hr : 0 ≤ right) (ht : 0 < left + right) :
    (Real.sqrt (left + right) * Real.sqrt (left / (left + right))) ^ 2 = left ∧
      (Real.sqrt (left + right) * Real.sqrt (right / (left + right))) ^ 2 = right := by
  constructor
  · rw [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (div_nonneg hl ht.le),
      mul_div_cancel₀ _ ht.ne']
  · rw [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (div_nonneg hr ht.le),
      mul_div_cancel₀ _ ht.ne']

end QatlibQuantumCircuits.BucketPrepare20
