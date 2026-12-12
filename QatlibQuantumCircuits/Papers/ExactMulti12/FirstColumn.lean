module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Option

/-! # Isolating the first basis label in multiqubit exact synthesis

Giles and Selinger, arXiv:1212.0506v3, Lemma 6, the block reduction after
the first column has become a basis vector.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactMulti12

open scoped BigOperators Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An orthonormal column matrix whose first column is the first basis vector
has a zero off-diagonal first row. -/
theorem first_row_zero (U : Matrix (Option I) (Option I) ℂ)
    (unitary : Uᴴ * U = 1) (first : U none none = 1) (zeros : ∀ i, U (some i) none = 0)
    (j : I) : U none (some j) = 0 := by
  have entry := congrArg (fun M : Matrix (Option I) (Option I) ℂ => M none (some j)) unitary
  have different : (none : Option I) ≠ some j := by simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne different] at entry
  have single :
      (∑ k : Option I, star (U k none) * U k (some j)) =
        star (U none none) * U none (some j) := by
    apply Finset.sum_eq_single
    · intro k _ hk
      cases k with
      | none => exact (hk rfl).elim
      | some i => simp [zeros i]
    · simp
  rw [single, first, star_one, one_mul] at entry
  exact entry

end QatlibQuantumCircuits.ExactMulti12
