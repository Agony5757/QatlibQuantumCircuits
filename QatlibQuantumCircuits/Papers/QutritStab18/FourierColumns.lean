module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-! # The orthogonal qutrit Fourier columns

Wang, arXiv:1803.00696v1, §3.1, Eq. (4).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QutritStab18

open scoped Matrix

/-- The third root of unity used in the qutrit Hadamard. -/
noncomputable def omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-- The paper's qutrit Hadamard before rescaling. -/
noncomputable def hadamard : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1; 1, omega, omega ^ 2; 1, omega ^ 2, omega]

/-- Its columns are orthogonal with squared norm three. -/
theorem hadamard_gram : hadamardᴴ * hadamard = (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have primitive : IsPrimitiveRoot omega 3 := by
    simpa only [omega, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have h3 : omega ^ 3 = 1 := primitive.pow_eq_one
  have hsum : 1 + omega + omega ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide)
  have h4 : omega ^ 4 = omega := by linear_combination omega * h3
  have hnorm : ‖omega‖ = 1 := by
    unfold omega
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul : (starRingEnd ℂ) omega * omega = 1 := by
    simp [Complex.conj_mul', hnorm]
  have hbar : (starRingEnd ℂ) omega = omega ^ 2 := by
    linear_combination (omega ^ 2) * hmul - ((starRingEnd ℂ) omega) * h3
  have hbar2 : (starRingEnd ℂ) (omega ^ 2) = omega := by
    rw [map_pow, hbar, ← pow_mul]
    exact h4
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply, hbar, hbar2] <;>
    first | linear_combination hsum | linear_combination 2 * h3 | linear_combination hsum + omega * h3

end QatlibQuantumCircuits.QutritStab18
