module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Permutations

/-!
# A coordinate check for the pivot row in §4.2

Goubault de Brugière et al., arXiv:2201.06508v1, p. 13, steps 1–3.
The symbol v must follow the column permutation. Using the original row
unchanged after a nontrivial column swap is generally incorrect.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

/-- For the two-wire swap matrix the first row originally has its
one in column 1. After swapping the columns the pivot is in column 0.
Adding the stored old row fails to clear the pivot, whereas using the
row in the new coordinates clears it. -/
theorem stale_pivot_row :
    let s := Equiv.swap (0 : Fin 2) 1
    let A := perm s
    let B := A * perm s
    IsUnit A ∧ A 0 1 = 1 ∧ B = 1 ∧ B 0 0 = 1 ∧
      (B 0 + A 0) 0 = 1 ∧ B 0 + B 0 = 0 := by
  intro s A B
  have eq : B = 1 := perm_cancel s
  have h : A 0 1 = 1 := by simp [A, s]
  have hz : A 0 0 = 0 := by simp [A, s]
  refine ⟨perm_unit _, h, eq, by rw [eq, Matrix.one_apply_eq], ?_, ?_⟩
  · rw [Pi.add_apply, hz, add_zero, eq, Matrix.one_apply_eq]
  · funext i
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) (B 0 i)

end QatlibQuantumCircuits.GreedyCnot22
