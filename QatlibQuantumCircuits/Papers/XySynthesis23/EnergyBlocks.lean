module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Energy conservation and Hamming-weight sectors

Bai and Marvian, arXiv:2309.11051v3, §II.A, Eqs. (7)–(10).
The weight labels generalize the computational-basis Hamming weights.
-/

@[expose] public section

namespace QatlibQuantumCircuits.XySynthesis23

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sector-label diagonal operator, in units where successive weights differ by one. -/
def numberOp (w : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (w i : ℂ)

/-- Commuting with the diagonal weight operator is equivalent to having zero matrix entries
between distinct weight sectors. -/
theorem commute_iff_blocks (w : ι → ℕ) (U : Matrix ι ι ℂ) :
    numberOp w * U = U * numberOp w ↔ ∀ i j, w i ≠ w j → U i j = 0 := by
  constructor
  · intro h i j hij
    have entry := congrArg (fun M : Matrix ι ι ℂ => M i j) h
    simp only [numberOp, Matrix.diagonal_mul, Matrix.mul_diagonal] at entry
    have zero : ((w i : ℂ) - (w j : ℂ)) * U i j = 0 := by
      rw [sub_mul, mul_comm (w j : ℂ), entry, sub_self]
    refine (mul_eq_zero.mp zero).resolve_left ?_
    exact sub_ne_zero.mpr (fun eq => hij (Nat.cast_injective eq))
  · intro h
    ext i j
    simp only [numberOp, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : w i = w j
    · rw [hij, mul_comm]
    · simp [h i j hij]

end QatlibQuantumCircuits.XySynthesis23
