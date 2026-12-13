module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel

/-! # The covariance term in a two-gate averaged error composition

Epstein, Cross, Magesan and Gambetta, arXiv:1308.2928v1, §II, Eqs. (2.1)–(2.2) and Assumption 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RbLimits13

open scoped BigOperators

/-- Replacing correlated two-gate errors by the product of their means leaves
an exact correction determined by the centered product. -/
theorem two_gate_mean_correction {I A : Type*} [Fintype I] [Ring A] [Algebra ℝ A]
    (w : I → ℝ) (a b : I → A) (total : ∑ i, w i = 1) :
    (∑ i, w i • (a i * b i)) - ((∑ i, w i • a i) * ∑ i, w i • b i) =
      ∑ i, w i • ((a i - ∑ j, w j • a j) * (b i - ∑ j, w j • b j)) := by
  let x := ∑ i, w i • a i
  let y := ∑ i, w i • b i
  change (∑ i, w i • (a i * b i)) - x * y = ∑ i, w i • ((a i - x) * (b i - y))
  have expansion (i : I) :
      w i • ((a i - x) * (b i - y)) =
        w i • (a i * b i) - (w i • a i) * y - x * (w i • b i) + w i • (x * y) := by
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  simp only [expansion, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_smul, total, one_smul]
  change (∑ i, w i • (a i * b i)) - x * y =
    (∑ i, w i • (a i * b i)) - x * y - x * y + x * y
  abel

end QatlibQuantumCircuits.RbLimits13
