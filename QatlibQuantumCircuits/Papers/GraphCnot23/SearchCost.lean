module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Counting row permutations and bounding the synthesis cost

Chen et al., arXiv:2310.00592v2, §§III.B and IV.A–B, Eqs. (3) and (5).
An ordered selection of length k is an injection from k positions to m rows.
The empty selection is included. Work here is in the paper's row-operation
model, with a separate charge for the tree traversals at each pivot.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open Finset

/-- Restricting a bijective initial placement to any set of admissible orders
leaves at most n! choices, also when there are no wires. -/
theorem placement_bound {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (numbering : V ≃ Fin n) (orders : Finset (Fin n ≃ V)) :
    orders.card ≤ n.factorial := by
  simpa only [Fintype.card_equiv numbering.symm, Fintype.card_fin] using
    Finset.card_le_univ orders

/-- Size of the search space in Eq. (3), before testing the XOR condition. -/
noncomputable def rowCandidates (m : ℕ) : ℕ :=
  ∑ k ∈ range (m + 1), Fintype.card (Fin k ↪ Fin m)

/-- A nonempty selection starts with any one row, then uses remaining rows only. -/
theorem rowCandidates_succ (m : ℕ) :
    rowCandidates (m + 1) = (m + 1) * rowCandidates m + 1 := by
  simp only [rowCandidates, Fintype.card_embedding_eq, Fintype.card_fin]
  rw [sum_range_succ', mul_sum]
  simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]

/-- The strict uniform bound on ordered row selections includes m = 0 and m = 1. -/
theorem rowCandidates_lt (m : ℕ) : rowCandidates m < 3 * m.factorial := by
  induction m with
  | zero => simp [rowCandidates]
  | succ m ih =>
    rw [rowCandidates_succ, Nat.factorial_succ]
    cases m with
    | zero => simp [rowCandidates]
    | succ m =>
      have h := Nat.mul_le_mul_left (m + 1 + 1)
        (show rowCandidates (m + 1) + 1 ≤ 3 * (m + 1).factorial from ih)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 3] at h
      omega

/-- With at most n available rows, c·n work per permutation costs at most
3c·n·n! in total, including the cost of generating the permutations. -/
theorem matching_cost {m n : ℕ} (hm : m ≤ n) (c : ℕ) :
    rowCandidates m * (c * n) ≤ 3 * c * n * n.factorial := by
  calc
    _ ≤ (3 * n.factorial) * (c * n) := Nat.mul_le_mul_right _
      ((rowCandidates_lt m).le.trans (Nat.mul_le_mul_left _ (Nat.factorial_le hm)))
    _ = _ := by ring

/-- Bound all n pivot costs even when different pivots have different row counts.
The constants a, b and c price quadratic tree work, linear sweeps, and a single
linear-time permutation test respectively. Initial mapping is charged separately. -/
theorem synthesis_cost {n : ℕ} (rows : Fin n → ℕ) (hr : ∀ i, rows i ≤ n)
    (a b c : ℕ) :
    (∑ i, (a * n^2 + b * n + rowCandidates (rows i) * (c * n))) ≤
      (a + b + 3 * c) * n^2 * n.factorial := by
  have hq : n^2 ≤ n * n.factorial := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.self_le_factorial _)
  have hl : n ≤ n * n.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  calc
    _ ≤ ∑ _i : Fin n, (a * (n * n.factorial) + b * (n * n.factorial) +
        3 * c * n * n.factorial) := by
      refine sum_le_sum fun i _ => Nat.add_le_add ?_ (matching_cost (hr i) c)
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hq) (Nat.mul_le_mul_left _ hl)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      ring

end QatlibQuantumCircuits.GraphCnot23
