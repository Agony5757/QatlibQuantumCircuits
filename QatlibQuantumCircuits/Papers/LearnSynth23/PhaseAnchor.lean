module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp

/-! # Removing a global phase at a nonzero matrix entry

Weiden et al., arXiv:2306.05622v1, §III.A, step 2 of the canonical
representation. The selected nonzero entry can be a shared first pivot.
-/

@[expose] public section

namespace QatlibQuantumCircuits.LearnSynth23

variable {I J : Type*}

/-- Rotate all entries so that the selected anchor becomes its real magnitude. -/
noncomputable def anchor (A : Matrix I J ℂ) (i : I) (j : J) : Matrix I J ℂ :=
  ((‖A i j‖ : ℂ) / A i j) • A

/-- Multiplying by a nonzero phase keeps the same set of nonzero matrix entries. -/
theorem same_support (A : Matrix I J ℂ) {z : ℂ} (nz : z ≠ 0) (i : I) (j : J) :
    (z • A) i j ≠ 0 ↔ A i j ≠ 0 := by
  simp [Matrix.smul_apply, smul_eq_mul, nz]

/-- The phase-anchored representative is unchanged under a unit-modulus scalar
when the chosen anchor is nonzero. -/
theorem anchor_invariant (A : Matrix I J ℂ) {z : ℂ} (unit : ‖z‖ = 1)
    (i : I) (j : J) (pivot : A i j ≠ 0) :
    anchor (z • A) i j = anchor A i j := by
  have nz : z ≠ 0 := by
    intro h
    simp [h] at unit
  ext i' j'
  simp only [anchor, Matrix.smul_apply, smul_eq_mul, norm_mul, unit, one_mul]
  field_simp

end QatlibQuantumCircuits.LearnSynth23
