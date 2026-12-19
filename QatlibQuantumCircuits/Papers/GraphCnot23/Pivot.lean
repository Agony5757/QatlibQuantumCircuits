module

public import QatlibQuantumCircuits.Papers.GraphCnot23.TreeSweep

/-!
# Isolating a pivot by two edge sweeps

Chen et al., arXiv:2310.00592v2, §IV.A–B. The second sweep uses the
support of the matching rows and the pivot. Its tree can differ from
the one used for the column. There is no cost assumption on finding
the matching rows or selecting the two trees.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open BinaryCircuit
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {s : Finset V} {i : V}

local notation "Mat" => Matrix V V (ZMod 2)

/-- Clear a column by an active edge word, starting even with a zero diagonal.
Invertibility supplies a nonzero column and earlier pivots exclude inactive rows. -/
theorem clear_column (linked : Linked G s) (hi : i ∈ s) {M : Mat}
    (inv : IsUnit M) (fixed : Isolated M s) :
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 2 * (s.card - 1) ∧
      UnitColumn (circuitParity gs * M) i := by
  let x := fun j => M j i
  have hx : x ≠ 0 := by
    intro hz
    let N : Mat := ↑inv.unit⁻¹
    have hm : N * M = 1 := inv.unit.inv_val
    have hzero (j : V) : M j i = 0 := congrFun hz j
    have he : (N * M) i i = 0 := by simp [Matrix.mul_apply, hzero]
    rw [hm, Matrix.one_apply_eq] at he
    exact one_ne_zero he
  have supp : ∀ j ∉ s, x j = 0 := by
    intro j hj
    exact (congrFun (fixed j hj).1 i).trans (Matrix.one_apply_ne
      (show j ≠ i from fun e => hj (e.symm ▸ hi)))
  obtain ⟨gs, edges, bound, clear, _⟩ := sweep_to_root linked hi x hx supp
  refine ⟨gs, edges, bound, fun j => ?_⟩
  change (circuitParity gs *ᵥ x) j = _
  rw [clear]
  by_cases ej : j = i <;> simp [ej, Matrix.one_apply]

/-- Route a prescribed XOR to the pivot row without using the pivot as
a control. The coefficient vector contains the pivot itself. -/
theorem route_row (linked : Linked G s) {y : V → ZMod 2}
    (pivot : y i = 1) (supp : ∀ j ∉ s, y j = 0) :
    ∃ ws : List (Cnot V), OnEdges G s ws ∧ ws.length ≤ 2 * (s.card - 1) ∧
      circuitParity ws i = y ∧ UnitColumn (circuitParity ws) i := by
  have hy : y ≠ 0 := fun h => one_ne_zero (pivot.symm.trans (congrFun h i))
  have hi : i ∈ s := by
    by_contra h
    exact one_ne_zero (pivot.symm.trans (supp i h))
  obtain ⟨gs, edges, bound, clear, keep⟩ := sweep_to_root linked hi y hy supp
  refine ⟨gs.map dual, edges.dual, by simpa, ?_, column_of_no_control ?_⟩
  · rw [dual_parity]
    have recover : circuitParity gs.reverse *ᵥ Pi.single i 1 = y := by
      rw [← clear, Matrix.mulVec_mulVec, circuitParity_rev_mul, Matrix.one_mulVec]
    rw [Matrix.mulVec_single_one] at recover
    exact recover
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact keep pivot f hf

/-- Use exactly the matching-row coefficients. The selected row is cleared,
and the column processed in the first sweep remains a unit column. -/
theorem clear_row (linked : Linked G s) (hi : i ∈ s) {M : Mat}
    (inv : IsUnit M) (fixed : Isolated M s) (col : UnitColumn M i) :
    ∃ ws : List (Cnot V), OnEdges G s ws ∧ ws.length ≤ 2 * (s.card - 1) ∧
      (circuitParity ws * M) i = (1 : Mat) i ∧ UnitColumn (circuitParity ws * M) i := by
  obtain ⟨S, ⟨sub, hsum⟩, _⟩ := target_rows_unique inv fixed hi col
  have hnot : i ∉ S := fun h => Finset.notMem_erase _ _ (sub h)
  let y := selector (insert i S)
  have pivot : y i = 1 := by simp [y, selector]
  have supp : ∀ j ∉ s, y j = 0 := by
    intro j hj
    have hn : j ∉ insert i S := by
      intro he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hj hi
      · exact hj (Finset.mem_of_mem_erase (sub h))
    simp [y, selector, hn]
  obtain ⟨ws, edges, bound, row, unit⟩ := route_row linked pivot supp
  refine ⟨ws, edges, bound, ?_, fun j => (col.mul_right _ j).trans (unit j)⟩
  have cancel : M i + M i = 0 := by
    funext j
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) (M i j)
  rw [Matrix.mul_apply_eq_vecMul, row, show y = selector (insert i S) from rfl,
    select_rows, Finset.sum_insert (f := fun j => M j) hnot, hsum, ← add_assoc, cancel, zero_add]

/-- One complete layer of the repaired elimination uses at most four gates per
other active wire. The remaining submatrix can be processed independently. -/
theorem isolate_pivot (linked : Linked G s) (hi : i ∈ s) {M : Mat} (inv : IsUnit M)
    (fixed : Isolated M s) :
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 4 * (s.card - 1) ∧
      Isolated (circuitParity gs * M) (s.erase i) := by
  obtain ⟨us, hu, lu, col⟩ := clear_column linked hi inv fixed
  obtain ⟨ws, hw, lw, row, unit⟩ :=
    clear_row linked hi ((word_unit us).mul inv) (hu.preserve fixed) col
  refine ⟨us ++ ws, hu.append hw, by rw [List.length_append]; omega, ?_⟩
  rw [circuitParity_append, mul_assoc]
  intro j hj
  by_cases e : j = i
  · subst j
    exact ⟨row, unit⟩
  · exact hw.preserve (hu.preserve fixed) j (fun h => hj (Finset.mem_erase.mpr ⟨e, h⟩))

end QatlibQuantumCircuits.GraphCnot23
