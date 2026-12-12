module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Fintype.BigOperators

/-! # Smooth split and positive merge

De Beaudrap and Horsman, arXiv:1704.08670v4, Lemma 1.
The smooth split copies a computational-basis label and the
positive merge is its adjoint.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SurgeryZx20

open Matrix

/-- The logical matrix of the smooth split. -/
def smoothSplit : Matrix (Bool × Bool) Bool ℂ :=
  Matrix.of fun output bit => if output = (bit, bit) then 1 else 0

/-- Merging the output of the corresponding split recovers the input. -/
theorem merge_after_split : smoothSplitᴴ * smoothSplit = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [smoothSplit, Matrix.mul_apply]

/-- Split after positive merge projects onto the equal-bit subspace. -/
theorem split_after_merge :
    smoothSplit * smoothSplitᴴ =
      Matrix.diagonal (fun label : Bool × Bool => if label.1 = label.2 then (1 : ℂ) else 0) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> simp [smoothSplit, Matrix.mul_apply]

end QatlibQuantumCircuits.SurgeryZx20
