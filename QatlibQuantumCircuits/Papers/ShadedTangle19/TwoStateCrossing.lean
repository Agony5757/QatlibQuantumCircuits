module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # A two-state self-transpose Hadamard crossing

Reutter and Vicary, arXiv:1805.01540v2, Theorem 2.2 and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ShadedTangle19

open scoped Matrix

/-- The entries of the crossing before uniform rescaling. -/
def entries : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; Complex.I, 1]

/-- The two-state crossing with the scalar factored out, as in Appendix A. -/
def crossing (scale : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := scale • entries

/-- The crossing is self-transpose for any scalar. -/
theorem crossing_transpose (scale : ℂ) : (crossing scale)ᵀ = crossing scale := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every entry of this crossing has the same modulus. -/
theorem crossing_flat (scale : ℂ) (i j : Fin 2) : ‖crossing scale i j‖ = ‖scale‖ := by
  fin_cases i <;> fin_cases j <;> simp [crossing, entries, smul_eq_mul]

/-- With the Appendix A modulus, the two-state crossing is unitary in the sense required
by the basic calculus. -/
theorem crossing_gram (scale : ℂ) (hs : ‖scale‖ = (Real.sqrt 2)⁻¹) :
    (crossing scale)ᴴ * crossing scale = 1 := by
  have gram : entriesᴴ * entries = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [entries, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have normSquare : (Real.sqrt 2)⁻¹ ^ 2 * 2 = (1 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have scalar : (star scale) * scale * 2 = 1 := by
    change (starRingEnd ℂ) scale * scale * 2 = 1
    rw [Complex.conj_mul', hs]
    exact_mod_cast normSquare
  rw [crossing, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gram,
    smul_smul, scalar, one_smul]

end QatlibQuantumCircuits.ShadedTangle19
