module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The expectation-vector purity certificate

Somma, arXiv:1811.08479v1, §IV.A, Eqs. (7)–(10).
The vectors contain the expectation values of the source's observables.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.CoherentState18

/-- The expectation overlap is bounded by the target's purity when the other
state has at most that purity. Equality forces agreement of every expectation. -/
theorem expectation_overlap_bound {ι : Type*} [Fintype ι] (target candidate : ι → ℝ)
    (bounded : (∑ i, candidate i ^ 2) ≤ ∑ i, target i ^ 2) :
    (∑ i, target i * candidate i) ≤ (∑ i, target i ^ 2) ∧
      ((∑ i, target i * candidate i) = (∑ i, target i ^ 2) → candidate = target) := by
  have distance : (∑ i, (candidate i - target i) ^ 2) =
      (∑ i, candidate i ^ 2) + (∑ i, target i ^ 2) - 2 * (∑ i, target i * candidate i) := by
    calc
      _ = ∑ i, (candidate i ^ 2 + target i ^ 2 - 2 * (target i * candidate i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have nonnegative : 0 ≤ ∑ i, (candidate i - target i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · linarith
  · intro equality
    have zeroDistance : (∑ i, (candidate i - target i) ^ 2) = 0 := by linarith
    funext i
    have coordinate : (candidate i - target i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 zeroDistance i (Finset.mem_univ _)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp coordinate)

/-- The same purity budget also bounds the absolute expectation overlap. -/
theorem absolute_overlap_bound {ι : Type*} [Fintype ι] (target candidate : ι → ℝ)
    (bounded : (∑ i, candidate i ^ 2) ≤ ∑ i, target i ^ 2) :
    |∑ i, target i * candidate i| ≤ ∑ i, target i ^ 2 := by
  have oppositeBudget : (∑ i, (-candidate i) ^ 2) ≤ ∑ i, target i ^ 2 := by
    simpa only [neg_sq] using bounded
  have opposite :=
    (expectation_overlap_bound target (fun i => -candidate i) oppositeBudget).1
  simp only [mul_neg, Finset.sum_neg_distrib] at opposite
  exact abs_le.mpr ⟨by linarith, (expectation_overlap_bound target candidate bounded).1⟩

end QatlibQuantumCircuits.CoherentState18
