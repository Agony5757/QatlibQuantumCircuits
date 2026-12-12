module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul

/-! # Single-wire composition of generalized Z-spiders

Wang, arXiv:2209.14894v2, Chapter 7, generalized spider rule
in Eq. (7.4). Coefficients are indexed by a finite basis of labels.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxThesis23

open Matrix
open scoped BigOperators

/-- The matrix semantics of a generalized Z-spider. Every term requires
all input and output coordinates to carry the same label. -/
def spider {K R : Type*} [Fintype K] [DecidableEq K] [Semiring R]
    (n m : ℕ) (coeff : K → R) : Matrix (Fin m → K) (Fin n → K) R :=
  Matrix.of fun row col => ∑ k, if (∀ i, row i = k) ∧ (∀ i, col i = k) then coeff k else 0

/-- A spider with one output indexed directly by the label type. -/
def toLabel {K R : Type*} [DecidableEq K] [Semiring R]
    (n : ℕ) (coeff : K → R) : Matrix K (Fin n → K) R :=
  Matrix.of fun k col => if ∀ i, col i = k then coeff k else 0

/-- A spider with one input indexed directly by the label type. -/
def fromLabel {K R : Type*} [DecidableEq K] [Semiring R]
    (m : ℕ) (coeff : K → R) : Matrix (Fin m → K) K R :=
  Matrix.of fun row k => if ∀ i, row i = k then coeff k else 0

/-- Contracting one wire fuses the spiders and multiplies their
coefficient functions pointwise. -/
theorem fuse_label {K R : Type*} [Fintype K] [DecidableEq K] [Semiring R]
    (n m : ℕ) (first second : K → R) :
    fromLabel m second * toLabel n first = spider n m (fun k => second k * first k) := by
  ext row col
  simp only [Matrix.mul_apply, fromLabel, toLabel, spider, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases out : ∀ i, row i = k <;> by_cases incoming : ∀ i, col i = k <;>
    simp [out, incoming]

end QatlibQuantumCircuits.ZxThesis23
