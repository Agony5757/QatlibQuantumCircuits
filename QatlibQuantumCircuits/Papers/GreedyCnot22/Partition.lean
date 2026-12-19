module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.BlockBound
import Mathlib.Tactic.Ring

/-!
# Arbitrary and uniform widths in the GreedyGE count

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3, Eqs. (4) and (5).
The extra final block in the rounded estimate handles divisibility explicitly.
Natural-number bounds are multiplied through by the positive denominator.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
  {ops : List (Fin n × Cnot (Fin n))}

/-- The expression in Eq. (4), starting with the block numbered i. -/
def indexedCost (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => i * w + 2^(w + 1) + indexedCost (i + 1) ws

private theorem indexed_bound (ws : List ℕ) (b : ℕ) :
    partitionCost ws + b * ws.sum ≤ indexedCost (b + 1) ws := by
  induction ws generalizing b with
  | nil => simp [indexedCost, partitionCost]
  | cons w ws ih =>
    rw [partitionCost, List.sum_cons, indexedCost]
    calc
      _ = ((b + 1) * w + 2^w) + (partitionCost ws + (b + 1) * ws.sum) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ w)) _) (ih (b + 1))

/-- Eq. (4) holds for every partition of the same execution trace. -/
theorem Trace.indexed_bound (tr : Trace A ops) (ws : List ℕ) (size : ws.sum = n) :
    ops.length ≤ indexedCost 1 ws := by
  exact (tr.partition_bound ws size).trans (by simpa using
    QatlibQuantumCircuits.GreedyCnot22.indexed_bound ws 0)

private theorem widths_sum (m k : ℕ) : (List.replicate m k).sum = m * k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Twice the bound for m equal blocks of k bits and an optional last
block of width r. Taking an empty tail avoids charging a spurious block. -/
private theorem uniform_cost (m k : ℕ) (tail : List ℕ) :
    2 * partitionCost (List.replicate m k ++ tail) =
      m * (m + 1) * k + 2 * m * 2^k + 2 * m * tail.sum + 2 * partitionCost tail := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, partitionCost, List.sum_append,
      widths_sum, Nat.mul_add, ih]
    ring

/-- Uniform blocks with k dividing n give a stronger form of Eq. (5).
For positive k divide through by 2k. -/
theorem Trace.uniform_bound (tr : Trace A ops) (m k : ℕ) (size : n = m * k) :
    2 * k * ops.length ≤ n^2 + k * n + 2 * n * 2^k := by
  have h := tr.partition_bound (List.replicate m k) ((widths_sum m k).trans size.symm)
  have hp := uniform_cost m k []
  simp only [List.append_nil, List.sum_nil, partitionCost, Nat.mul_zero, Nat.add_zero] at hp
  calc
    _ ≤ 2 * k * partitionCost (List.replicate m k) := Nat.mul_le_mul_left _ h
    _ = k * (2 * partitionCost (List.replicate m k)) := by ring
    _ = _ := by rw [hp, size]; ring

private theorem last_width (m k r : ℕ) (hr : r ≤ k) :
    2 * partitionCost (List.replicate m k ++ [r]) ≤
      (m + 1) * (m + 2) * k + 2 * (m + 1) * 2^k := by
  rw [uniform_cost]
  simp only [List.sum_singleton, partitionCost, List.sum_nil, Nat.zero_add, Nat.add_zero]
  calc
    _ ≤ m * (m + 1) * k + 2 * m * 2^k + 2 * m * k + 2 * (k + 2^k) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)
        (Nat.mul_le_mul_left _ (Nat.add_le_add hr (Nat.pow_le_pow_right (by decide) hr)))
    _ = _ := by ring

/-- A bound with no divisibility assumption, valid at every positive
width at most n. It retains the leading coefficient in Eq. (5). -/
theorem Trace.rounded_bound (tr : Trace A ops) {k : ℕ} (pos : 0 < k) (le : k ≤ n) :
    k * (2 * ops.length) ≤ n^2 + 9 * 2^k * n := by
  let m := n / k
  let r := n % k
  have hr : r ≤ k := (Nat.mod_lt n pos).le
  have size : m * k + r = n := Nat.div_add_mod' _ _
  have sum : (List.replicate m k ++ [r]).sum = n := by
    rw [List.sum_append, widths_sum, List.sum_singleton, size]
  have trbound := tr.partition_bound _ sum
  have pad : (m + 1) * k ≤ n + k := by rw [Nat.succ_mul]; omega
  have small : k ≤ 2^k := (Nat.lt_two_pow_self).le
  calc
    _ ≤ k * ((m + 1) * (m + 2) * k + 2 * (m + 1) * 2^k) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 2 trbound).trans (last_width m k r hr))
    _ = ((m + 1) * k)^2 + (m + 1) * k * k + 2 * ((m + 1) * k) * 2^k := by ring
    _ ≤ (n + k)^2 + (n + k) * k + 2 * (n + k) * 2^k :=
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left pad _)
        (Nat.mul_le_mul_right _ pad))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pad))
    _ = n^2 + (3 * k * n + 2 * k * k) + (2 * n * 2^k + 2 * k * 2^k) := by ring
    _ ≤ n^2 + (3 * 2^k * n + 2 * 2^k * n) + (2 * n * 2^k + 2 * n * 2^k) := by
      exact Nat.add_le_add
        (Nat.add_le_add_left (Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ small) le)) _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) _)
    _ = _ := by ring

end QatlibQuantumCircuits.GreedyCnot22
