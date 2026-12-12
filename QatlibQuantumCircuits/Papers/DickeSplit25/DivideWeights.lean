module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity

/-! # Normalization of the Dicke divide amplitudes

The deterministic Dicke-state preparation study arXiv:2505.15413v1, §II,
distributes the excitation number using square roots of binomial weights.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.DickeSplit25

/-- The squared amplitudes of the divide step sum to one whenever the
total excitation count is within the two block sizes. -/
theorem divide_weights_normalized (m n excitations : ℕ) (feasible : excitations ≤ m + n) :
    (∑ i ∈ Finset.antidiagonal excitations,
      (Real.sqrt (((m.choose i.1 : ℝ) * (n.choose i.2 : ℝ)) /
        ((m + n).choose excitations : ℝ))) ^ 2) = 1 := by
  have coefficient : (0 : ℝ) < ((m + n).choose excitations : ℝ) := by
    exact_mod_cast Nat.choose_pos feasible
  have vandermonde : ((m + n).choose excitations : ℝ) =
      ∑ i ∈ Finset.antidiagonal excitations, (m.choose i.1 : ℝ) * (n.choose i.2 : ℝ) := by
    exact_mod_cast Nat.add_choose_eq m n excitations
  calc
    _ = ∑ i ∈ Finset.antidiagonal excitations,
        ((m.choose i.1 : ℝ) * (n.choose i.2 : ℝ)) / ((m + n).choose excitations : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Real.sq_sqrt (by positivity)
    _ = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← vandermonde]
      exact mul_inv_cancel₀ coefficient.ne'

end QatlibQuantumCircuits.DickeSplit25
