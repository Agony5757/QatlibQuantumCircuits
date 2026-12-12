module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace-square bound by the Pauli-transfer unitarity

Dirkse, Helsen and Wehner, arXiv:1808.00850v2, Eqs. (2)–(3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.UnitarityRb19

open scoped BigOperators Matrix

/-- The squared normalized diagonal trace of a finite real transfer matrix
is bounded by its normalized sum of squared entries. -/
theorem normalized_trace_sq_le {V : Type*} [Fintype V] [Nonempty V]
    (A : Matrix V V ℝ) :
    (A.trace / (Fintype.card V : ℝ)) ^ 2 ≤
      (∑ i, ∑ j, A i j ^ 2) / (Fintype.card V : ℝ) := by
  have positive : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have diagonal : (∑ i, A i i ^ 2) ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have cauchy : A.trace ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, A i i ^ 2 := by
    simpa [Matrix.trace] using Finset.sum_mul_sq_le_sq_mul_sq
      (R := ℝ) Finset.univ (fun _ : V => (1 : ℝ)) (fun i => A i i)
  have scaled : A.trace ^ 2 / (Fintype.card V : ℝ) ≤ ∑ i, ∑ j, A i j ^ 2 :=
    (div_le_iff₀ positive).2
      ((cauchy.trans (mul_le_mul_of_nonneg_left diagonal positive.le)).trans_eq (mul_comm _ _))
  rw [div_pow, pow_two (Fintype.card V : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right scaled positive.le

end QatlibQuantumCircuits.UnitarityRb19
