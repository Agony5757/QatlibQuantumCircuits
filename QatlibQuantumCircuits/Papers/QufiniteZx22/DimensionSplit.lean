module

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Dimension splitting and binding are inverse matrices

Wang, arXiv:2104.06429v5, Table 2 and Remark 5.1. A wire with
product dimension is converted between a flat index and its pair of
finite coordinates.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QufiniteZx22

open Matrix

/-- The dimension splitter in the ordered product basis. -/
def splitDim (m n : ℕ) {R : Type*} [Zero R] [One R] :
    Matrix (Fin m × Fin n) (Fin (m * n)) R :=
  finProdFinEquiv.toPEquiv.toMatrix

/-- The lexicographic label read by the splitter. -/
theorem split_entry (m n : ℕ) {R : Type*} [Zero R] [One R]
    (i : Fin m) (j : Fin n) (k : Fin (m * n)) :
    splitDim m n (R := R) (i, j) k = if k.val = j.val + n * i.val then 1 else 0 := by
  by_cases h : k.val = j.val + n * i.val
  · have eq : k = finProdFinEquiv (i, j) := Fin.ext h
    simp [splitDim, eq, PEquiv.toMatrix_apply]
  · have ne : k ≠ finProdFinEquiv (i, j) := fun eq => h (congrArg Fin.val eq)
    simp [splitDim, h, Ne.symm ne, PEquiv.toMatrix_apply]

/-- Binding after splitting restores every flat index. -/
theorem bind_split (m n : ℕ) {R : Type*} [Semiring R] :
    (splitDim m n (R := R))ᵀ * splitDim m n (R := R) = 1 := by
  simp only [splitDim, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  rw [Matrix.submatrix_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.apply_symm_apply,
    Matrix.one_apply]
  simp

/-- Splitting after binding restores every ordered pair of indices. -/
theorem split_bind (m n : ℕ) {R : Type*} [Semiring R] :
    splitDim m n (R := R) * (splitDim m n (R := R))ᵀ = 1 := by
  simp only [splitDim, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [PEquiv.toMatrix_apply, Matrix.one_apply]

end QatlibQuantumCircuits.QufiniteZx22
