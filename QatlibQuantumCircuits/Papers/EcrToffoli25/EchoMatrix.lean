module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The first normalized ECR matrix in the two-qubit computational basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open Matrix
namespace QatlibQuantumCircuits.EcrToffoli25

/-- The printed ECR matrix before the factor (1/\sqrt 2), in basis order 00, 01, 10, 11. -/
def numerator : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, Complex.I;
     1, 0, -Complex.I, 0;
     0, Complex.I, 0, 1;
     -Complex.I, 0, 1, 0]

/-- The exact displayed numerator matrix squares to twice the identity. -/
theorem numerator_square : numerator * numerator = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator, Matrix.mul_apply, Fin.sum_univ_four, Complex.I_mul_I, one_add_one_eq_two]

/-- Eq. (19), including the printed normalization. -/
noncomputable def echo : Matrix (Fin 4) (Fin 4) ℂ :=
  ((↑(Real.sqrt 2) : ℂ)⁻¹) • numerator

/-- Including the factor inverse square root of two gives an involution on the two-qubit basis
space. -/
theorem echo_involution : echo * echo = 1 := by
  have hsq : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [echo, Matrix.smul_mul, Matrix.mul_smul, numerator_square, smul_smul, smul_smul,
    ← mul_inv, hsq, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

end QatlibQuantumCircuits.EcrToffoli25
