module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Matrix.Mul

/-! # Cofactors and multiplication of matrix-valued Boolean expressions

Ying and Ji, arXiv:2010.03032v1, Theorem 3.1 and Definition 4.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SymbolicVer20

open scoped BigOperators

/-- Weight a matrix by a Boolean condition. -/
def select {X Y : Type*} (bit : Bool) (A : Matrix X Y ℂ) : Matrix X Y ℂ :=
  if bit then A else 0

/-- The two Boolean matrix cofactors reconstruct the function for every value of the
selected input variable, with all other variables held fixed. -/
theorem shannon_matrix {X Y : Type*} (F : Bool → Matrix X Y ℂ) (b : Bool) :
    F b = select (!b) (F false) + select b (F true) := by
  cases b <;> simp [select]

/-- Products of two finite matrix-valued Boolean expressions combine their guards by
conjunction and their coefficients by matrix multiplication. -/
theorem multiply_expressions {I J X Y Z : Type*} [Fintype I] [Fintype J] [Fintype Y]
    (A : I → Matrix X Y ℂ) (B : J → Matrix Y Z ℂ) (f : I → Bool) (g : J → Bool) :
    (∑ i, select (f i) (A i)) * (∑ j, select (g j) (B j)) =
      ∑ ij : I × J, select (f ij.1 && g ij.2) (A ij.1 * B ij.2) := by
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  cases f i <;> cases g j <;> simp [select]

end QatlibQuantumCircuits.SymbolicVer20
