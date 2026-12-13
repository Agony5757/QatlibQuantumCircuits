module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # Immanants of diagonal passive-optical matrices

Amaro-Alcalá, arXiv:2511.00842v2, §D, the symmetric-group immanant formula.
-/

@[expose] public section

namespace QatlibQuantumCircuits.KostantRb26

open scoped BigOperators

/-- The finite character-weighted permutation formula for an immanant. -/
def immanant {I : Type*} [Fintype I] [DecidableEq I]
    (character : Equiv.Perm I → ℂ) (m : Matrix I I ℂ) : ℂ :=
  ∑ σ, character σ * ∏ i, m i (σ i)

/-- Only the identity permutation can contribute a nonzero product on a
diagonal matrix, so the answer is the diagonal product times the identity character. -/
theorem diagonal_immanant {I : Type*} [Fintype I] [DecidableEq I]
    (character : Equiv.Perm I → ℂ) (diagonal : I → ℂ) :
    immanant character (Matrix.diagonal diagonal) = character 1 * ∏ i, diagonal i := by
  classical
  unfold immanant
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp
  · intro σ _ hσ
    have moved : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    obtain ⟨i, hi⟩ := moved
    have atZero : Matrix.diagonal diagonal i (σ i) = 0 := by
      simp [Ne.symm hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) atZero, mul_zero]
  · simp

end QatlibQuantumCircuits.KostantRb26
