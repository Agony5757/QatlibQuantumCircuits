module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-! # The transpose sectors for real randomized benchmarking

Hashagen, Flammia, Gross and Wallman, arXiv:1801.06121v3, §2.1, Eqs. (11a)–(11c).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RealRb18

open scoped Matrix

/-- The projection onto the symmetric sector of the transpose involution. -/
noncomputable def symmetricPart {V : Type*} (A : Matrix V V ℂ) : Matrix V V ℂ :=
  (1 / 2 : ℂ) • (A + Aᵀ)

/-- The projection onto the antisymmetric sector of the transpose involution. -/
noncomputable def antisymmetricPart {V : Type*} (A : Matrix V V ℂ) : Matrix V V ℂ :=
  (1 / 2 : ℂ) • (A - Aᵀ)

/-- The two transpose eigenspaces give a complete split of every matrix. -/
theorem transpose_sector_sum {V : Type*} (A : Matrix V V ℂ) :
    symmetricPart A + antisymmetricPart A = A := by
  unfold symmetricPart antisymmetricPart
  rw [← smul_add, show (A + Aᵀ) + (A - Aᵀ) = (2 : ℂ) • A by
    rw [two_smul]
    abel, smul_smul]
  norm_num

/-- The two sectors have transpose eigenvalues one and minus one. -/
theorem transpose_sector_actions {V : Type*} (A : Matrix V V ℂ) :
    (symmetricPart A)ᵀ = symmetricPart A ∧ (antisymmetricPart A)ᵀ = -antisymmetricPart A := by
  constructor
  · simp [symmetricPart, add_comm]
  · rw [antisymmetricPart, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
      ← smul_neg, neg_sub]

/-- All trace is carried by the symmetric part. -/
theorem antisymmetric_trace_zero {V : Type*} [Fintype V] (A : Matrix V V ℂ) :
    (antisymmetricPart A).trace = 0 := by
  simp [antisymmetricPart]

end QatlibQuantumCircuits.RealRb18
