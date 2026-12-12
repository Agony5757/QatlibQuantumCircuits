module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

/-! # Regrouping finite quantum path amplitudes by their output label

Zhang, Shang, Zhang, Zhang, Du and Guo, arXiv:2411.12297v1, Definition 6 and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PathEquiv24

open scoped BigOperators

/-- Sum exactly the weights of paths having the selected boundary label. -/
def subpathAmplitude {P Y : Type*} [Fintype P] [DecidableEq Y]
    (output : P → Y) (weight : P → ℂ) (label : Y) : ℂ :=
  ∑ p, if output p = label then weight p else 0

/-- A finite linear continuation can be evaluated either on grouped amplitudes or on
each path separately. -/
theorem continue_subpaths {P Y : Type*} [Fintype P] [Fintype Y] [DecidableEq Y]
    (output : P → Y) (weight : P → ℂ) (continuation : Y → ℂ) :
    (∑ label, continuation label * subpathAmplitude output weight label) =
      ∑ p, continuation (output p) * weight p := by
  simp only [subpathAmplitude, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp

/-- Agreement of the grouped amplitudes implies agreement in every finite linear continuation. -/
theorem contextual_amplitudes_equal {P Q Y : Type*} [Fintype P] [Fintype Q] [Fintype Y] [DecidableEq Y]
    (outputP : P → Y) (outputQ : Q → Y) (weightP : P → ℂ) (weightQ : Q → ℂ)
    (h : subpathAmplitude outputP weightP = subpathAmplitude outputQ weightQ)
    (continuation : Y → ℂ) :
    (∑ p, continuation (outputP p) * weightP p) =
      ∑ q, continuation (outputQ q) * weightQ q := by
  rw [← continue_subpaths outputP weightP, ← continue_subpaths outputQ weightQ, h]

end QatlibQuantumCircuits.PathEquiv24
