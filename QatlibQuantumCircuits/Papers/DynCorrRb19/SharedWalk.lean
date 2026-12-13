module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Normed.Module.Basic

/-! # The Pauli walk under a fully correlated scalar error

Edmunds and collaborators, arXiv:1909.10727v1, §II, Eq. (1) and Fig. 1(e).
-/

@[expose] public section

namespace QatlibQuantumCircuits.DynCorrRb19

open scoped BigOperators

/-- A common error over all steps rescales the whole sequence-specific
walk vector, as in the fully correlated regime. -/
theorem shared_walk {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℝ V]
    (step : I → V) (error : ℝ) :
    (∑ i, error • step i) = error • ∑ i, step i := by
  rw [Finset.smul_sum]

/-- The squared walk length under a common error is the intrinsic squared
length multiplied by the square of that error. -/
theorem shared_walk_squared_norm {I V : Type*} [Fintype I] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (step : I → V) (error : ℝ) :
    ‖(∑ i, error • step i)‖ ^ 2 = error ^ 2 * ‖(∑ i, step i)‖ ^ 2 := by
  rw [shared_walk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end QatlibQuantumCircuits.DynCorrRb19
