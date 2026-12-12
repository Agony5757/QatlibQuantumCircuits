module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Rescaling traceless observables with cycle benchmarking

Ville and collaborators, arXiv:2104.08785v2, Eqs. (1)–(2) and (8).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QiteRc22

open scoped BigOperators

/-- A common nonzero attenuation can be removed from every finite Pauli-linear
observable by the same division. -/
theorem uniform_attenuation_rescales {P : Type*} [Fintype P]
    (weight ideal : P → ℝ) {decay : ℝ} (h : decay ≠ 0) :
    (∑ p, weight p * (decay * ideal p)) / decay = ∑ p, weight p * ideal p := by
  simp_rw [mul_left_comm (weight _) decay]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ h]

/-- After common rescaling, the residual error is the observable's weighted
sum of the deviations of its individual attenuation factors. -/
theorem nonuniform_attenuation_residual {P : Type*} [Fintype P]
    (weight ideal decay : P → ℝ) {scale : ℝ} (h : scale ≠ 0) :
    (∑ p, weight p * (decay p * ideal p)) / scale - (∑ p, weight p * ideal p) =
      ∑ p, weight p * ((decay p - scale) / scale * ideal p) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  field_simp

end QatlibQuantumCircuits.QiteRc22
