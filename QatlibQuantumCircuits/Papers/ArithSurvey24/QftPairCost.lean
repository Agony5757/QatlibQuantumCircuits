module

public import Mathlib.Algebra.BigOperators.Intervals

/-! # Counting controlled phases in a Fourier-transform block

arXiv:2406.03867v1, §3, QFT cost metrics and Fig. 7.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.ArithSurvey24

/-- In a triangular QFT pattern the wire at stage i meets each of the
i earlier wires once. -/
def phaseCount (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, i

/-- A QFT and its inverse require the same number of pair phases. The
two blocks together have n(n-1) pair phases. -/
theorem two_block_phase_count (n : ℕ) :
    phaseCount n + phaseCount n = n * (n - 1) := by
  rw [← Nat.mul_two]
  exact Finset.sum_range_id_mul_two n

/-- Adding one wire contributes one pair phase for each prior wire. -/
theorem phase_count_succ (n : ℕ) : phaseCount (n + 1) = phaseCount n + n := by
  unfold phaseCount
  exact Finset.sum_range_succ ..

end QatlibQuantumCircuits.ArithSurvey24
