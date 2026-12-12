module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # The real matrix representation with one auxiliary wire

Jeandel, Perdrix and Vilmart, arXiv:1702.00934v2, Corollary 14.
With the source's auxiliary-wire sign convention, the real block
matrix is real-part times identity plus imaginary-part times the
quarter-turn matrix.
-/

@[expose] public section

namespace QatlibQuantumCircuits.YCalc18

open Matrix
open scoped BigOperators

/-- Add one Boolean coordinate to represent real and imaginary parts. -/
def encode {M N : Type*} (matrix : Matrix M N ℂ) : Matrix (M × Bool) (N × Bool) ℝ :=
  Matrix.of fun a b =>
    if a.2 = b.2 then (matrix a.1 b.1).re
    else if a.2 then -(matrix a.1 b.1).im else (matrix a.1 b.1).im

/-- The top diagonal block is the real part of the original matrix. -/
theorem real_block {M N : Type*} (matrix : Matrix M N ℂ) (i : M) (j : N) :
    encode matrix (i, false) (j, false) = (matrix i j).re := by simp [encode]

/-- The upper off-diagonal block is the imaginary part. -/
theorem imaginary_block {M N : Type*} (matrix : Matrix M N ℂ) (i : M) (j : N) :
    encode matrix (i, false) (j, true) = (matrix i j).im := by simp [encode]

/-- Real encoding preserves composition of rectangular matrices. -/
theorem encode_mul {M N O : Type*} [Fintype N]
    (left : Matrix M N ℂ) (right : Matrix N O ℂ) :
    encode (left * right) = encode left * encode right := by
  ext ⟨i, a⟩ ⟨j, b⟩
  cases a <;> cases b <;>
    simp [encode, Matrix.mul_apply, Fintype.sum_prod_type, Complex.mul_re, Complex.mul_im,
      Complex.re_sum, Complex.im_sum, ← Finset.sum_neg_distrib] <;>
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> ring

end QatlibQuantumCircuits.YCalc18
