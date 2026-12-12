module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-! # The global phase of the squared-entry mean

Weiden et al., arXiv:2504.15990v1, §III.B and Figure 2, before
phase halving and the subsequent sign convention.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NeuralClifford25

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- The complex mean of the squared entries of a square matrix. -/
noncomputable def squaredMean (U : Matrix I I ℂ) : ℂ :=
  (∑ i, ∑ j, U i j ^ 2) / (Fintype.card I : ℂ) ^ 2

/-- Multiplication by a common scalar multiplies the squared-entry mean by the squared scalar. -/
theorem squaredMean_smul (z : ℂ) (U : Matrix I I ℂ) :
    squaredMean (z • U) = z ^ 2 * squaredMean U := by
  simp only [squaredMean, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]

/-- When the squared mean is nonzero, the entrywise squared ratios after normalization
do not depend on the choice of nonzero global scalar. -/
theorem normalized_square (z : ℂ) (hz : z ≠ 0) (U : Matrix I I ℂ) (i j : I) :
    (z • U) i j ^ 2 / squaredMean (z • U) = U i j ^ 2 / squaredMean U := by
  rw [squaredMean_smul, Matrix.smul_apply, smul_eq_mul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hz)

end QatlibQuantumCircuits.NeuralClifford25
