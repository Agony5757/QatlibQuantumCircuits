module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The stabilizer incidence fraction in direct benchmarking

Proctor and collaborators, arXiv:1807.07975v3, DRB simulations and the Pauli-eigenstate fraction.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DirectRb19

open scoped BigOperators

/-- Double counting a finite incidence table equates the row-rate total
and the column-rate total when both total incidences are uniform. -/
theorem incidence_totals {S P : Type*} [Fintype S] [Fintype P]
    (incidence : S → P → ℝ) (perState perPauli : ℝ)
    (rows : ∀ s, ∑ p, incidence s p = perState)
    (cols : ∀ p, ∑ s, incidence s p = perPauli) :
    (Fintype.card S : ℝ) * perState = (Fintype.card P : ℝ) * perPauli := by
  calc
    _ = ∑ s, ∑ p, incidence s p := by simp [rows, nsmul_eq_mul]
    _ = ∑ p, ∑ s, incidence s p := Finset.sum_comm
    _ = _ := by simp [cols, nsmul_eq_mul]

/-- Under equal incidences per Pauli, the population fraction for a fixed
Pauli equals the fraction of Paulis in the stabilizer of each state. -/
theorem normalized_incidence_fraction {S P : Type*} [Fintype S] [Fintype P]
    [Nonempty S] [Nonempty P] (incidence : S → P → ℝ) (perState perPauli : ℝ)
    (rows : ∀ s, ∑ p, incidence s p = perState)
    (cols : ∀ p, ∑ s, incidence s p = perPauli) :
    perPauli / (Fintype.card S : ℝ) = perState / (Fintype.card P : ℝ) := by
  have stateCount : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have pauliCount : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_div_iff stateCount pauliCount).2
  rw [mul_comm perPauli, mul_comm perState]
  exact (incidence_totals incidence perState perPauli rows cols).symm

/-- The nonidentity Pauli incidence fraction simplifies to one over the
Hilbert-space dimension plus one for a nontrivial dimension. -/
theorem eigenstate_fraction (dimension : ℝ) (hm : dimension ≠ 1) (hp : dimension ≠ -1) :
    (dimension - 1) / (dimension ^ 2 - 1) = 1 / (dimension + 1) := by
  have left : dimension - 1 ≠ 0 := sub_ne_zero.mpr hm
  have right : dimension + 1 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  rw [show dimension ^ 2 - 1 = (dimension - 1) * (dimension + 1) by ring]
  field_simp

end QatlibQuantumCircuits.DirectRb19
