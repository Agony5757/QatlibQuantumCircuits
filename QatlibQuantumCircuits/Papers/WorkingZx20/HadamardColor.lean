module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Hadamard self-inversion and Pauli color change

Van de Wetering, arXiv:2012.13966v1, §2.3, Eqs. (14)–(16).
The normalized Hadamard changes the computational and X bases.
-/

@[expose] public section

namespace QatlibQuantumCircuits.WorkingZx20

open Matrix

/-- The unnormalized Walsh matrix on the two Boolean labels. -/
def walsh : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => if a && b then -1 else 1

/-- The phase flip in the computational basis. -/
def phaseFlip : Matrix Bool Bool ℝ :=
  Matrix.diagonal fun bit => if bit then -1 else 1

/-- The bit flip in the computational basis. -/
def bitFlip : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => if a = !b then 1 else 0

/-- Normalize the two-codeword Walsh matrix. -/
noncomputable def hadamard : Matrix Bool Bool ℝ :=
  (Real.sqrt 2)⁻¹ • walsh

private theorem normalization : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]

/-- Two consecutive normalized Hadamards are the identity. -/
theorem hadamard_squared : hadamard * hadamard = 1 := by
  have matrix : walsh * walsh = (2 : ℝ) • (1 : Matrix Bool Bool ℝ) := by
    ext a b
    cases a <;> cases b <;> norm_num [Matrix.mul_apply, walsh]
  rw [hadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, normalization, matrix, smul_smul]
  norm_num

/-- Conjugation by Hadamard interchanges the phase flip with the bit flip. -/
theorem hadamard_color_change : hadamard * phaseFlip * hadamard = bitFlip := by
  have matrix : walsh * phaseFlip * walsh = (2 : ℝ) • bitFlip := by
    ext a b
    cases a <;> cases b <;> norm_num [Matrix.mul_apply, phaseFlip, bitFlip, walsh, Matrix.diagonal]
  rw [hadamard, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    normalization, matrix, smul_smul]
  norm_num

end QatlibQuantumCircuits.WorkingZx20
