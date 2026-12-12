module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-! # Off-diagonal row mass and diagonal fidelity

Weiden et al., arXiv:2409.00433v6, §4.1, the row bound in the proof of Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DiagPrecision24

open scoped BigOperators Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A unitary row has diagonal squared modulus equal to one minus the off-diagonal
squared mass in that row. -/
theorem diagonal_mass (U : Matrix I I ℂ) (hU : U * Uᴴ = 1) (i : I) :
    Complex.normSq (U i i) = 1 - ∑ j ∈ Finset.univ.erase i, Complex.normSq (U i j) := by
  have row := congrArg (fun M : Matrix I I ℂ => M i i) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at row
  have total : (∑ j, Complex.normSq (U i j)) = 1 := by
    have real := congrArg Complex.re row
    simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.one_re] using real
  have split := Finset.sum_erase_add (s := Finset.univ) (fun j => Complex.normSq (U i j))
    (Finset.mem_univ i)
  linarith

/-- When one row's off-diagonal mass is bounded by a squared tolerance, the
diagonal squared modulus is at least one minus the same tolerance squared. -/
theorem diag_ge (U : Matrix I I ℂ) (hU : U * Uᴴ = 1) (i : I) {ε : ℝ}
    (small : (∑ j ∈ Finset.univ.erase i, Complex.normSq (U i j)) ≤ ε ^ 2) :
    1 - ε ^ 2 ≤ Complex.normSq (U i i) := by
  rw [diagonal_mass U hU i]
  exact sub_le_sub_left small 1

end QatlibQuantumCircuits.DiagPrecision24
