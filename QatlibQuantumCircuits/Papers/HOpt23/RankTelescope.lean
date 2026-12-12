module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Rank certificate for a Hadamard count

Vandaele et al., arXiv:2302.07040v3, §3.1, proof of Theorem 1.
The certificate records the rank at each recursive call and charges one
precisely when that call inserts a Hadamard gate.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.HOpt23

/-- The cumulative charge equals the drop between the first and current rank. -/
theorem rank_certificate (rank charge : ℕ → ℕ) (steps : ℕ)
    (step : ∀ i < steps, rank i = charge i + rank (i + 1)) :
    (∑ i ∈ Finset.range steps, charge i) + rank steps = rank 0 := by
  induction steps with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, ← step n (Nat.lt_succ_self n)]
      exact ih (fun i hi => step i (Nat.lt_trans hi (Nat.lt_succ_self n)))

/-- The total Hadamard charge equals the initial rank when the algorithm's
certificate ends at zero rank. -/
theorem count_eq_initial_rank (rank : ℕ → ℕ) (hadamard : ℕ → Bool) (steps : ℕ)
    (step : ∀ i < steps, rank i = (if hadamard i then 1 else 0) + rank (i + 1))
    (final : rank steps = 0) :
    (∑ i ∈ Finset.range steps, if hadamard i then 1 else 0) = rank 0 := by
  simpa only [final, add_zero] using
    rank_certificate rank (fun i => if hadamard i then 1 else 0) steps step

end QatlibQuantumCircuits.HOpt23
