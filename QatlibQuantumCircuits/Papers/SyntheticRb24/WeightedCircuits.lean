module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic

/-! # Signed circuit weights for synthetic gates

Fan, Murray, Ladd, Young and Blume-Kohout, arXiv:2412.18578v3, §II C and Eq. (11).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SyntheticRb24

open scoped BigOperators

/-- With a fixed observable and remaining circuit, a synthetic gate's weighted
linear combination can be recovered by processing the physical-circuit outputs. -/
theorem one_synthetic_gate {I A : Type*} [Fintype I] [Semiring A] [Algebra ℝ A]
    (observe : A →ₗ[ℝ] ℝ) (weight : I → ℝ) (gate : I → A) :
    observe (∑ i, weight i • gate i) = ∑ i, weight i * observe (gate i) := by
  simp only [map_sum, map_smul, smul_eq_mul]

/-- For two synthetic gates, the signed circuit weights factor as one
coefficient per substituted gate. -/
theorem two_synthetic_gates {I J A : Type*} [Fintype I] [Fintype J] [Semiring A] [Algebra ℝ A]
    (observe : A →ₗ[ℝ] ℝ) (w : I → ℝ) (u : J → ℝ)
    (gate : I → A) (other : J → A) :
    observe ((∑ i, w i • gate i) * ∑ j, u j • other j) =
      ∑ i, ∑ j, (w i * u j) * observe (gate i * other j) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_smul,
    smul_eq_mul]
  rw [Finset.sum_comm]

end QatlibQuantumCircuits.SyntheticRb24
