module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

/-! # Regrouping adjacent segment tables across their shared boundary

Sutcliffe, arXiv:2409.00828v1, §3 and Table 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxPartition24

open scoped BigOperators

/-- The merged table stores a single summed scalar for each pair of external labels. -/
theorem merge_segment_table {R A B C : Type*} [Semiring R] [Fintype B]
    (L : Matrix A B R) (M : Matrix B C R) (a : A) (c : C) :
    (L * M) a c = ∑ b, L a b * M b c :=
  Matrix.mul_apply

/-- A cached merge of the left pair gives the same result as the complete two-boundary
reference sum with a third segment. -/
theorem cached_pair_contraction {R A B C D : Type*} [Semiring R] [Fintype B] [Fintype C]
    (L : Matrix A B R) (M : Matrix B C R) (N : Matrix C D R) (a : A) (d : D) :
    ((L * M) * N) a d = ∑ b, ∑ c, L a b * M b c * N c d := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The expanded lookup table and the merged table have exactly the expected index counts. -/
theorem segment_table_index_counts {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] :
    Fintype.card (A × B × C) = Fintype.card (A × C) * Fintype.card B := by
  simp only [Fintype.card_prod]
  ac_rfl

end QatlibQuantumCircuits.ZxPartition24
