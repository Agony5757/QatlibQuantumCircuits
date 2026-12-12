module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Unitarity defect of the computational block

Long et al., arXiv:2511.13194v3, Eq. (7), measures departure from
unitarity by the trace of the squared Gram-matrix error.
-/

@[expose] public section

namespace QatlibQuantumCircuits.IsingBraid25

open Matrix
open scoped ComplexOrder

/-- The unitarity defect of a square computational block. -/
def unitarityDefect {ι : Type*} [Fintype ι] [DecidableEq ι] (block : Matrix ι ι ℂ) : ℂ :=
  let error := blockᴴ * block - 1
  trace (errorᴴ * error)

/-- The real part of the source's defect is nonnegative. -/
theorem unitarityDefect_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (block : Matrix ι ι ℂ) : 0 ≤ (unitarityDefect block).re := by
  let error := blockᴴ * block - 1
  change 0 ≤ (trace (errorᴴ * error)).re
  rw [trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ ((errorᴴ * error) i i).re
  rw [mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- A computational block has zero defect exactly at the unitary Gram matrix. -/
theorem unitarityDefect_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (block : Matrix ι ι ℂ) :
    unitarityDefect block = 0 ↔ blockᴴ * block = 1 := by
  unfold unitarityDefect
  rw [trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero]

end QatlibQuantumCircuits.IsingBraid25
