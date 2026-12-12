module

public import QatlibQuantumCircuits.Papers.QutritStab18.FourierColumns

/-! # The qutrit Fourier matrix as three alternating phase rotations

Gong and Wang, arXiv:1704.05955v1, §2 and Theorem 4.3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QutritEuler17

open QutritStab18
open scoped Matrix

/-- The green rotation by four pi over three on both nonzero qutrit labels. -/
noncomputable def green : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, omega ^ 2, omega ^ 2]

/-- The opposite-colour rotation in the Fourier basis, using unnormalized matrices. -/
noncomputable def red : Matrix (Fin 3) (Fin 3) ℂ := hadamard * green * hadamardᴴ

private theorem primitive : IsPrimitiveRoot omega 3 := by
  simpa only [omega, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem cube : omega ^ 3 = 1 := primitive.pow_eq_one

private theorem geometric : 1 + omega + omega ^ 2 = 0 := by
  simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide)

private theorem conjugate : (starRingEnd ℂ) omega = omega ^ 2 := by
  have hnorm : ‖omega‖ = 1 := by
    unfold omega
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul : (starRingEnd ℂ) omega * omega = 1 := by simp [Complex.conj_mul', hnorm]
  linear_combination omega ^ 2 * hmul - ((starRingEnd ℂ) omega) * cube

private theorem conjugate_sq : (starRingEnd ℂ) (omega ^ 2) = omega := by
  rw [map_pow, conjugate, ← pow_mul]
  linear_combination omega * cube

private theorem fourth : omega ^ 4 = omega := by linear_combination omega * cube
private theorem fifth : omega ^ 5 = omega ^ 2 := by linear_combination omega ^ 2 * cube
private theorem sixth : omega ^ 6 = 1 := by linear_combination (omega ^ 3 + 1) * cube

/-- The red phase matrix has one diagonal and one off-diagonal coefficient. -/
theorem red_entries (i j : Fin 3) :
    red i j = if i = j then 1 + 2 * omega ^ 2 else 1 - omega ^ 2 := by
  unfold red green
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Fin.sum_univ_three, conjugate, conjugate_sq] <;>
    (try ring_nf) <;> (try simp only [cube, fourth, fifth, sixth]) <;>
    linear_combination geometric

/-- Green, red and green produce a scalar multiple of the qutrit Fourier matrix. -/
theorem euler_matrix :
    green * red * green = (1 + 2 * omega ^ 2) • hadamard := by
  ext i j
  simp only [green, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rw [red_entries]
  fin_cases i <;> fin_cases j <;> norm_num [hadamard] <;>
    ring_nf <;> (try simp only [cube, fourth, sixth]) <;>
    first
    | linear_combination geometric
    | linear_combination -geometric
    | left; linear_combination -geometric

/-- The scalar of the Euler decomposition is nonzero. -/
theorem euler_scalar_ne_zero : 1 + 2 * omega ^ 2 ≠ 0 := by
  have nw : omega ≠ 0 := Complex.exp_ne_zero _
  have n1 : omega ≠ 1 := primitive.ne_one (by decide)
  have form : 1 + 2 * omega ^ 2 = omega * (omega - 1) := by
    linear_combination geometric
  rw [form]
  exact mul_ne_zero nw (sub_ne_zero.mpr n1)

end QatlibQuantumCircuits.QutritEuler17
