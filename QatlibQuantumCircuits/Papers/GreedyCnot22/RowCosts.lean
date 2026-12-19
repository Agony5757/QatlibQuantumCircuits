module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Permutations
public import QatlibQuantumCircuits.Papers.GraphCnot23.KeyQubits
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Entry-count objective and incremental updates

Goubault de Brugière et al., arXiv:2201.06508v1, §5. Each row of a
reversible binary map is nonzero. Equality in the resulting bound on
the total weight forces a single one per row at distinct positions.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset
open scoped Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A N : Matrix (Fin n) (Fin n) (ZMod 2)}

/-- Hamming weight of row i. -/
def rowWeight (A : Mat) (i : Fin n) : ℕ := (univ.filter fun j => A i j = 1).card

/-- The objective h_sum in §5, counting all one entries. -/
def entries (A : Mat) : ℕ := ∑ i, rowWeight A i

/-- Every row of an invertible binary matrix contains a one. -/
theorem row_weight_pos (inv : IsUnit A) (i : Fin n) : 0 < rowWeight A i := by
  apply card_pos.mpr
  by_contra none
  have empty (j : Fin n) : A i j = 0 := by
    apply (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide)
    intro h
    exact none ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let M : Mat := ↑inv.unit⁻¹
  have right : A * M = 1 := inv.unit.mul_inv
  have eq : (A * M) i i = 0 := by simp [Matrix.mul_apply, empty]
  rw [right, Matrix.one_apply_eq] at eq
  exact one_ne_zero eq

/-- Permutation matrices have exactly one one per row. -/
theorem perm_weight (σ : Equiv.Perm (Fin n)) (i : Fin n) : rowWeight (perm σ) i = 1 := by
  apply card_eq_one.mpr
  refine ⟨σ i, ?_⟩
  ext j
  rw [mem_filter, mem_singleton, perm_apply]
  simp [eq_comm]

/-- Weight-one rows of an invertible matrix specify a permutation. -/
theorem permutation_of_weights (inv : IsUnit A) (h : ∀ i, rowWeight A i = 1) :
    ∃ σ, A = perm σ := by
  have ex (i : Fin n) : ∃ j, (univ.filter fun k => A i k = 1) = {j} :=
    card_eq_one.mp (h i)
  choose f hf using ex
  have values (i j : Fin n) : A i j = if f i = j then 1 else 0 := by
    have one : A i j = 1 ↔ f i = j := by
      simpa [eq_comm] using (show j ∈ (univ.filter fun k => A i k = 1) ↔ j ∈ ({f i} : Finset _) by
        rw [hf])
    split
    · exact one.mpr (by assumption)
    · exact (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ (mt one.mp (by assumption))
  have inj : Function.Injective f := by
    intro i j e
    let M : Mat := ↑inv.unit⁻¹
    have right : A * M = 1 := inv.unit.mul_inv
    have same : A i = A j := funext fun k => by rw [values, values, e]
    have eq : (A * M) i = (A * M) j := by
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul A M j, same]
    rw [right] at eq
    by_contra ne
    exact one_ne_zero ((Matrix.one_apply_eq j).symm.trans
      ((congrFun eq.symm j).trans (Matrix.one_apply_ne ne)))
  refine ⟨Equiv.ofBijective f inj.bijective_of_finite, ?_⟩
  ext i j
  rw [perm_apply]
  exact values i j

/-- Characterize equality in the minimum of h_sum over invertible matrices. -/
theorem entries_minimum (inv : IsUnit A) :
    n ≤ entries A ∧ (entries A = n ↔ ∃ σ, A = perm σ) := by
  have base : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  have ge (i : Fin n) (_ : i ∈ univ) : 1 ≤ rowWeight A i := row_weight_pos inv i
  refine ⟨base.ge.trans (sum_le_sum ge), ?_, ?_⟩
  · intro eq
    apply permutation_of_weights inv
    intro i
    by_contra ne
    have strict : (∑ _j : Fin n, (1 : ℕ)) < entries A :=
      sum_lt_sum ge ⟨i, mem_univ _, lt_of_le_of_ne (row_weight_pos inv i) (Ne.symm ne)⟩
    exact (ne_of_lt strict) (base.trans eq.symm)
  · rintro ⟨σ, rfl⟩
    simp [entries, perm_weight]

/-- Adding a row to A updates its inverse by a column operation in the
opposite direction. Both products with the new inverse are identities. -/
theorem inverse_update (left : N * A = 1) (right : A * N = 1) (g : Cnot (Fin n)) :
    (N * g.parity) * (g.parity * A) = 1 ∧
    (g.parity * A) * (N * g.parity) = 1 ∧
    N * g.parity = N.updateCol g.control (fun i => N i g.control + N i g.target) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc g.parity, g.parity_sq, one_mul, left]
  · rw [mul_assoc, ← mul_assoc A, right, one_mul, g.parity_sq]
  · exact (GraphCnot23.edge_cnot_elimination
      (G := (⊤ : SimpleGraph (Fin n))) ((SimpleGraph.top_adj _ _).mpr g.distinct) N).2

private theorem weight_delta (A : Mat) (g : Cnot (Fin n)) :
    entries (g.parity * A) + rowWeight A g.target =
      entries A + rowWeight (g.parity * A) g.target := by
  have rest : ∑ i ∈ univ.erase g.target, rowWeight (g.parity * A) i =
      ∑ i ∈ univ.erase g.target, rowWeight A i := by
    apply sum_congr rfl
    intro i hi
    rw [rowWeight, rowWeight, Cnot.parity_mul]
    simp only [Matrix.updateRow_ne (mem_erase.mp hi).1]
  rw [entries, entries, ← add_sum_erase _ _ (mem_univ g.target),
    ← add_sum_erase _ (rowWeight A) (mem_univ g.target), rest]
  omega

/-- A cached change in h_sum survives any update whose target is outside
both rows read by the candidate. Equality is cross-added to avoid Nat subtraction. -/
theorem untouched_cost (A : Mat) (update test : Cnot (Fin n))
    (hc : test.control ≠ update.target) (ht : test.target ≠ update.target) :
    entries (test.parity * (update.parity * A)) + entries A =
      entries (test.parity * A) + entries (update.parity * A) := by
  have old : rowWeight (update.parity * A) test.target = rowWeight A test.target := by
    simp only [rowWeight, Cnot.parity_mul, Matrix.updateRow_ne ht]
  have new : rowWeight (test.parity * (update.parity * A)) test.target =
      rowWeight (test.parity * A) test.target := by
    simp only [rowWeight, Cnot.parity_mul, Matrix.updateRow_self,
      Matrix.updateRow_ne hc, Matrix.updateRow_ne ht]
  have a := weight_delta A test
  have b := weight_delta (update.parity * A) test
  omega

end QatlibQuantumCircuits.GreedyCnot22
