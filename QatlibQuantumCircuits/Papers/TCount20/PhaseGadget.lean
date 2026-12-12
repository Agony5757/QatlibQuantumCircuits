module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Parity

/-! # Fusion of two parity phase gadgets

Kissinger and van de Wetering, arXiv:1903.10477v3, §4.3, Eq. (8).
A phase gadget attaches a phase to odd-parity basis labels.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TCount20

open Matrix

/-- The diagonal parity phase for a chosen Boolean parity predicate. -/
noncomputable def gadget {Label : Type*} [DecidableEq Label]
    (parity : Label → Bool) (angle : ℝ) : Matrix Label Label ℂ :=
  Matrix.diagonal fun label =>
    if parity label then Complex.exp ((angle : ℂ) * Complex.I) else 1

/-- Two gadgets with the same parity fuse by adding their angles. -/
theorem fuse_gadgets {Label : Type*} [DecidableEq Label] [Fintype Label]
    (parity : Label → Bool) (first second : ℝ) :
    gadget parity first * gadget parity second = gadget parity (first + second) := by
  simp only [gadget, Matrix.diagonal_mul_diagonal]
  congr 1
  funext label
  cases parity label <;> simp [add_mul, Complex.exp_add]

/-- Two gadgets at odd multiples of π/4 fuse to a gadget at an even
multiple of π/4. -/
theorem fuse_odd_quarter_turns {Label : Type*} [DecidableEq Label] [Fintype Label]
    (parity : Label → Bool) (quarter : ℝ) {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    ∃ c : ℤ, Even c ∧ gadget parity (a * quarter) * gadget parity (b * quarter) =
      gadget parity (c * quarter) := by
  refine ⟨a + b, ha.add_odd hb, ?_⟩
  rw [fuse_gadgets]
  push_cast
  rw [add_mul]

end QatlibQuantumCircuits.TCount20
