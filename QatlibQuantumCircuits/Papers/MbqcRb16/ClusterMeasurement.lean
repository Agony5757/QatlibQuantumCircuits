module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! # Pauli byproducts of one linear-cluster measurement

Alexander, Turner and Bartlett, arXiv:1605.08053v2, Figure 1 and Eqs. (2.11)–(2.12).
-/

@[expose] public section

namespace QatlibQuantumCircuits.MbqcRb16

open scoped BigOperators

/-- The unnormalized controlled-Z state on an input site and its plus-state neighbor. -/
def cluster (input : Fin 2 → ℂ) (left right : Fin 2) : ℂ :=
  if left = 1 ∧ right = 1 then -input left else input left

/-- Contraction against the two equatorial measurement outcomes, with both
common normalization factors omitted. -/
def measured (input : Fin 2 → ℂ) (phase : ℂ) (outcome : Bool) (right : Fin 2) : ℂ :=
  ∑ left, (if left = 0 then 1 else if outcome then -phase else phase) * cluster input left right

/-- The positive measurement branch gives the explicit Hadamard-phase output column. -/
theorem positive_outcome (input : Fin 2 → ℂ) (phase : ℂ) :
    measured input phase false =
      ![input 0 + phase * input 1, input 0 - phase * input 1] := by
  funext i
  fin_cases i <;> simp [measured, cluster, Fin.sum_univ_two, sub_eq_add_neg]

/-- The negative measurement outcome exchanges the two output amplitudes,
so its correction is exactly a Pauli X. -/
theorem negative_outcome_swap (input : Fin 2 → ℂ) (phase : ℂ) (i : Fin 2) :
    measured input phase true i = measured input phase false (Fin.rev i) := by
  fin_cases i <;> norm_num [measured, cluster, Fin.sum_univ_two, Fin.rev]

end QatlibQuantumCircuits.MbqcRb16
