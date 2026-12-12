module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Lagrange

/-! # Spectral interpolation of a logical operator

Toffano and Dubois, arXiv:1703.10788v4, §2, Eqs. (1)–(3).
The operator is represented in the eigenbasis of the seed.
-/

@[expose] public section

namespace QatlibQuantumCircuits.EigenLogic17

open scoped Polynomial

/-- Evaluate a scalar polynomial on the spectrum of the seed in its diagonal basis. -/
def spectralEval {ι F : Type*} [DecidableEq ι] [Semiring F]
    (spectrum : ι → F) (polynomial : F[X]) : Matrix ι ι F :=
  Matrix.diagonal (fun i => polynomial.eval (spectrum i))

/-- The source's Lagrange basis polynomial gives the corresponding coordinate
projector when the seed has pairwise distinct eigenvalues. -/
theorem basis_projector {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (spectrum : ι → F) (distinct : Function.Injective spectrum) (index : ι) :
    spectralEval spectrum (Lagrange.basis Finset.univ spectrum index) =
      Matrix.diagonal (fun i => if i = index then 1 else 0) := by
  unfold spectralEval
  congr 1
  funext i
  by_cases same : i = index
  · subst i
    simpa using Lagrange.eval_basis_self distinct.injOn (Finset.mem_univ index)
  · simpa [same] using (Lagrange.eval_basis_of_ne (v := spectrum)
      (s := Finset.univ) (Ne.symm same) (Finset.mem_univ i))

/-- Interpolating the assigned logical values realizes the specified diagonal
logical operator on every eigenvector. -/
theorem interpolate_logical_values {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (spectrum : ι → F) (distinct : Function.Injective spectrum) (value : ι → F) :
    spectralEval spectrum (Lagrange.interpolate Finset.univ spectrum value) =
      Matrix.diagonal value := by
  unfold spectralEval
  congr 1
  funext i
  exact Lagrange.eval_interpolate_at_node value distinct.injOn (Finset.mem_univ i)

/-- The truth table of an arity-`n` connective has `m ^ n` entries
and admits `m ^ (m ^ n)` different label assignments. -/
theorem logical_assignment_counts (m n : ℕ) :
    Fintype.card (Fin n → Fin m) = m ^ n ∧
      Fintype.card ((Fin n → Fin m) → Fin m) = m ^ (m ^ n) := by
  simp

end QatlibQuantumCircuits.EigenLogic17
