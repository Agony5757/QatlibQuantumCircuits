module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-!
# The target-aided rows after clearing a pivot column

Chen et al., arXiv:2310.00592v2, §IV.A, Definition 2. A linear system
for row coefficients acts on the left. The support of a row of the inverse
selects exactly the pivot and its auxiliary rows, independently of the
numerical labels in the chosen elimination order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

local notation "Mat" => Matrix V V (ZMod 2)

/-- The column of the current pivot has already been reduced. -/
def UnitColumn (M : Mat) (i : V) : Prop := ∀ j, M j i = (1 : Mat) j i

/-- Completed wires have unit rows and unit columns, leaving an active block. -/
def Isolated (M : Mat) (active : Finset V) : Prop :=
  ∀ j ∉ active, M j = (1 : Mat) j ∧ UnitColumn M j

/-- A cleared column of the right factor selects a column of the left factor. -/
theorem UnitColumn.mul_right {M : Mat} {i : V} (hi : UnitColumn M i) (A : Mat) (j : V) :
    (A * M) j i = A j i := by
  unfold UnitColumn at hi
  calc
    _ = (A * (1 : Mat)) j i := by simp only [Matrix.mul_apply, hi]
    _ = _ := by rw [mul_one]

/-- A unit column is fixed by inversion. -/
theorem UnitColumn.inverse {M N : Mat} {i : V} (hi : UnitColumn M i) (inv : N * M = 1) :
    UnitColumn N i := by
  intro j
  rw [← hi.mul_right N, inv]

/-- The indicator of a set of rows, interpreted in the binary field. -/
def selector (rows : Finset V) (j : V) : ZMod 2 := if j ∈ rows then 1 else 0

/-- Left multiplication by an indicator computes the XOR of the chosen rows. -/
theorem select_rows (rows : Finset V) (M : Mat) :
    selector rows ᵥ* M = ∑ j ∈ rows, M j := by
  rw [Matrix.vecMul_eq_sum]
  simp only [selector, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun j => j ∈ rows) (f := fun j => M j)]
  simp

/-- The inverse row is supported on the active block and contains the pivot. -/
theorem inverse_pivot {s : Finset V} {i : V} {M N : Mat}
    (inv : N * M = 1) (fixed : Isolated M s) (hi : i ∈ s) (col : UnitColumn M i) :
    N i i = 1 ∧ ∀ j ∉ s, N i j = 0 := by
  refine ⟨(col.inverse inv i).trans (Matrix.one_apply_eq _), ?_⟩
  intro j hj
  rw [(fixed j hj).2.inverse inv i, Matrix.one_apply_ne (show i ≠ j from
    fun he => hj (he ▸ hi))]

/-- Invertibility makes every XOR of a subset of rows unique. -/
theorem row_sum_injective {M : Mat} (hinv : IsUnit M) :
    Function.Injective (fun S : Finset V => ∑ j ∈ S, M j) := by
  obtain ⟨U, rfl⟩ := hinv
  intro S T h
  have e : selector S = selector T := by
    have he : selector S ᵥ* (U : Mat) = selector T ᵥ* (U : Mat) := by
      rw [select_rows, select_rows]
      exact h
    have hm := congrArg (fun x => x ᵥ* (↑U⁻¹ : Mat)) he
    simpa only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] using hm
  ext j
  have hj := congrFun e j
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [selector, hs, ht] at hj ⊢

/-- Definition 2 holds for a unique subset of the remaining rows. The empty
subset is allowed when the pivot row is already a unit vector. -/
theorem target_rows_unique {s : Finset V} {i : V} {M : Mat}
    (hinv : IsUnit M) (fixed : Isolated M s) (hi : i ∈ s) (col : UnitColumn M i) :
    ∃! S : Finset V, S ⊆ s.erase i ∧ (∑ j ∈ S, M j) = M i + (1 : Mat) i := by
  let N : Mat := ↑hinv.unit⁻¹
  have inv : N * M = 1 := hinv.unit.inv_val
  obtain ⟨pivot, outside⟩ := inverse_pivot inv fixed hi col
  let T := Finset.univ.filter fun j => N i j = 1
  have hit : i ∈ T := by simp [T, pivot]
  have key : selector T = N i := by
    funext j
    have binary : ∀ x : ZMod 2, (if x = 1 then (1 : ZMod 2) else 0) = x := by decide
    simpa [selector, T] using binary (N i j)
  have sum : (∑ j ∈ T, M j) = (1 : Mat) i := by
    rw [← select_rows, key, ← Matrix.mul_apply_eq_vecMul, inv]
  have sub : T.erase i ⊆ s.erase i := by
    intro j hj
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hj
    refine Finset.mem_erase.mpr ⟨hne, ?_⟩
    by_contra h
    exact zero_ne_one ((outside j h).symm.trans (Finset.mem_filter.mp ht).2)
  have eq : (∑ j ∈ T.erase i, M j) = M i + (1 : Mat) i := by
    rw [← sum, ← Finset.add_sum_erase T (fun j => M j) hit, ← add_assoc]
    have cancel : M i + M i = 0 := by
      funext j
      exact (show ∀ x : ZMod 2, x + x = 0 by decide) (M i j)
    rw [cancel, zero_add]
  exact ⟨_, ⟨sub, eq⟩, fun S hS => row_sum_injective hinv (hS.2.trans eq.symm)⟩

end QatlibQuantumCircuits.GraphCnot23
