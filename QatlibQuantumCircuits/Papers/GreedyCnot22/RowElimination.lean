module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-!
# Correctness of the row update and reversal in GreedyGE

Goubault de Brugière et al., arXiv:2201.06508v1, §3.1, Algorithm 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit
open scoped BigOperators

/-- A GreedyGE row addition from an earlier to a later row of a unit lower triangular matrix
keeps the matrix unit lower triangular, and clears every matching entry in the selected rows. -/
theorem greedy_step {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    {i j : Fin n} (hij : i < j)
    (triangular : ∀ r c, r < c → A r c = 0) (diagonal : ∀ r, A r r = 1) :
    let B := (Cnot.parity ⟨i, j, hij.ne⟩) * A
    (∀ r c, r < c → B r c = 0) ∧
      (∀ r, B r r = 1) ∧
      (∀ c, A i c = A j c → B j c = 0) := by
  dsimp only
  rw [Cnot.parity_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro r c hrc
    by_cases hr : r = j
    · subst r
      simp [triangular _ _ hrc, triangular _ _ (hij.trans hrc)]
    · simp [hr, triangular _ _ hrc]
  · intro r
    by_cases hr : r = j
    · subst r
      simp [diagonal, triangular _ _ hij]
    · simp [hr, diagonal]
  · intro c hc
    simp only [Matrix.updateRow_self, Pi.add_apply, hc]
    rw [← two_mul]
    have h : (2 : ZMod 2) = 0 := by decide
    rw [h, zero_mul]

/-- Whenever a GreedyGE elimination trace reduces its input to the identity, the returned reversed
gate list synthesizes that input. This applies to any valid choices of rows during elimination. -/
theorem reverse_synthesizes {V : Type*} [Fintype V] [DecidableEq V]
    (gs : List (Cnot V)) (A : Matrix V V (ZMod 2)) (done : circuitParity gs * A = 1) :
    circuitParity gs.reverse = A := by
  calc
    circuitParity gs.reverse = circuitParity gs.reverse * (circuitParity gs * A) := by rw [done, mul_one]
    _ = A := by rw [← mul_assoc, circuitParity_rev_mul, one_mul]

/-- The geometric row-operation budget for the distinct-prefix phase in §3.3.
The term indexed by `j` charges `j+2` operations to each of `2^(k-1-j)` rows. -/
theorem distinct_prefix_bound (k : ℕ) :
    (∑ j ∈ Finset.range k, (j + 2) * 2 ^ (k - 1 - j)) + (k + 3) = 3 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ j ∈ Finset.range k, (j + 2) * 2 ^ (k - j)) =
          (∑ j ∈ Finset.range k, (j + 2) * 2 ^ (k - 1 - j)) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hpow : k - j = k - 1 - j + 1 := by omega
      rw [hpow, pow_succ, mul_assoc]
    change (∑ j ∈ Finset.range k, (j + 2) * 2 ^ (k + 1 - 1 - j)) +
      (k + 2) * 2 ^ (k + 1 - 1 - k) + (k + 1 + 3) = 3 * 2 ^ (k + 1)
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hsum, pow_succ]
    omega

end QatlibQuantumCircuits.GreedyCnot22
