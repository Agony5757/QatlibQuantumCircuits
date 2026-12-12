module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # The scalar of the one-qubit Hadamard Euler rule

Vilmart, arXiv:1812.09114v1, Figure 1, rule (HD).
-/

@[expose] public section

namespace QatlibQuantumCircuits.NearOptimal18

open scoped Matrix

/-- The Z-basis quarter-turn used in the Euler decomposition. -/
def phaseZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The X-basis quarter-turn in the computational basis. -/
noncomputable def phaseX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + Complex.I) / 2, (1 - Complex.I) / 2;
     (1 - Complex.I) / 2, (1 + Complex.I) / 2]

/-- The unnormalized Hadamard matrix. -/
def walsh : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The three Euler factors give the Hadamard with its exact complex scalar. -/
theorem hadamard_euler_scalar :
    phaseZ * phaseX * phaseZ = ((1 + Complex.I) / 2) • walsh := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseZ, phaseX, walsh, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> simp <;> ring

/-- The basis-change matrix in the rule, with its standard normalization. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • walsh

/-- The phase correction of (HD) produces the normalized Hadamard exactly. -/
theorem hadamard_euler :
    Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) • (phaseZ * phaseX * phaseZ) = hadamard := by
  have rootPositive : 0 < Real.sqrt 2 := by positivity
  have scale : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have phase : Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, Real.cos_pi_div_four, scale]
    · simp [Complex.exp_im, Complex.mul_re, Complex.mul_im, Real.sin_pi_div_four, scale]
  have product : (1 - Complex.I) * ((1 + Complex.I) / 2) = 1 := by
    apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  rw [hadamard_euler_scalar, hadamard, phase, smul_smul, mul_assoc, product, mul_one]

end QatlibQuantumCircuits.NearOptimal18
