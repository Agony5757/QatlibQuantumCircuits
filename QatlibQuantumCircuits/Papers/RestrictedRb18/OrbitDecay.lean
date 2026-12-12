module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Pauli mixture eigenvalues and restricted benchmarking decays

Brown and Eastin, arXiv:1801.04042v1, §II, Pauli-channel eigenvalues.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RestrictedRb18

open scoped BigOperators

/-- The signed average of Pauli commutation signs is determined by the
total weight of anticommuting terms. -/
theorem pauli_eigenvalue_from_anticommuting_weight {I : Type*} [Fintype I]
    (weight : I → ℝ) (flip : I → Bool) (total : ∑ j, weight j = 1) :
    (∑ j, if flip j then -weight j else weight j) =
      1 - 2 * ∑ j ∈ Finset.univ.filter (fun i => flip i = true), weight j := by
  have split j : (if flip j then -weight j else weight j) =
      weight j - (if flip j then 2 * weight j else 0) := by
    cases flip j
    · simp
    · simp
      ring
  simp only [split, Finset.sum_sub_distrib, total]
  rw [Finset.sum_filter, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  cases flip j <;> simp

/-- Repetition of a linear channel multiplies an eigenvector by consecutive powers
of its one-cycle eigenvalue. -/
theorem iterate_eigenvector {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (T : M →ₗ[ℝ] M) (x : M) (rate : ℝ) (eigen : T x = rate • x) (n : ℕ) :
    (T^[n]) x = rate ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, eigen, smul_smul, pow_succ]

end QatlibQuantumCircuits.RestrictedRb18
