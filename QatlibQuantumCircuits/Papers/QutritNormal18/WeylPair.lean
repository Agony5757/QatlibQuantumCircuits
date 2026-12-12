module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Weyl generator relation for the single-qutrit Clifford group

Prakash et al., arXiv:1803.03228v2, §III.A, Eqs. (1)–(3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QutritNormal18

/-- The cyclic shift on the three computational qutrit labels. -/
def shift {R : Type*} [Semiring R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The single-qutrit clock gate for a cube-root phase. -/
def clock {R : Type*} [Semiring R] (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, ω, ω ^ 2]

/-- The clock and shift commute up to the specified cubic phase. -/
theorem clock_shift {R : Type*} [CommSemiring R] (ω : R) (root : ω ^ 3 = 1) :
    clock ω * shift = ω • ((shift : Matrix (Fin 3) (Fin 3) R) * clock ω) := by
  have cube : ω * (ω * ω) = 1 := by
    simpa only [pow_succ' ω 2, pow_two] using root
  ext i j
  rw [clock, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [shift, pow_two, cube]

end QatlibQuantumCircuits.QutritNormal18
