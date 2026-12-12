module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Contribution of one omitted phase to the diagonal error

Zhang et al., arXiv:2412.01869v1, §3.2, equation (2), and §3.3.1.
Use the squared half-Euclidean distance on the complex diagonals.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open scoped BigOperators

/-- Square of the half-Euclidean distance between two diagonals. -/
noncomputable def diagonalErrorSq {I : Type*} [Fintype I] (a b : I → ℂ) : ℝ :=
  ∑ i, (‖a i - b i‖ / 2) ^ 2

/-- Omitting a phase of value `z` supported on `active` incurs exactly one contribution
of `(‖1-z‖/2)²` per affected basis label. The retained diagonal has unit-modulus entries. -/
theorem omit_one {I : Type*} [Fintype I] [DecidableEq I] (active : Finset I)
    (base : I → ℂ) (unit : ∀ i, ‖base i‖ = 1) (z : ℂ) :
    diagonalErrorSq base (fun i => base i * (if i ∈ active then z else 1)) =
      (active.card : ℝ) * (‖1 - z‖ / 2) ^ 2 := by
  classical
  calc
    _ = ∑ i : I, if i ∈ active then (‖1 - z‖ / 2) ^ 2 else 0 := by
      unfold diagonalErrorSq
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ active
      · simp only [hi, ite_true]
        rw [← mul_one_sub, norm_mul, unit, one_mul]
      · simp [hi]
    _ = _ := by rw [← Finset.sum_filter]; simp

end QatlibQuantumCircuits.ApproxDiag24
