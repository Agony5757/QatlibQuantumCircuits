module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Cut-rank symmetry and the contraction work bound

Kuyanov and Kissinger, arXiv:2603.06764v2, Definition 2.4 and Proposition 4.1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RankWidth26

open scoped Matrix BigOperators

/-- Changing which side of a cut indexes rows transposes its binary adjacency matrix. -/
theorem cut_rank_transpose {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y (ZMod 2)) :
    Aᵀ.rank = A.rank :=
  Matrix.rank_transpose A

/-- The trivalent width contribution is at most twice the cut-rank bound. -/
theorem trivalent_bound {a b c R : ℕ} (ha : a ≤ R) (hb : b ≤ R) :
    min (a + b) (min (a + c) (b + c)) ≤ 2 * R := by
  exact (min_le_left _ _).trans (by omega)

/-- If all local widths are at most twice the rank bound, the total work sum is bounded by
the vertex count times four to that bound. -/
theorem contraction_work_bound {V : Type*} [Fintype V] (width : V → ℕ) (R : ℕ)
    (h : ∀ v, width v ≤ 2 * R) : (∑ v, 2 ^ width v) ≤ Fintype.card V * 4 ^ R := by
  calc
    (∑ v, 2 ^ width v) ≤ ∑ _v : V, 2 ^ (2 * R) :=
      Finset.sum_le_sum fun v _ => Nat.pow_le_pow_right (by decide) (h v)
    _ = Fintype.card V * 4 ^ R := by rw [pow_mul]; simp

end QatlibQuantumCircuits.RankWidth26
