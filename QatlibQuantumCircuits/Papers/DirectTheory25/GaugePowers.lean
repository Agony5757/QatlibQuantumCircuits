module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Transfer-matrix gauge invariance in direct randomized benchmarking

Polloreno and collaborators, arXiv:2302.13853v2, §6.5, Eqs. (92)–(94).
-/

@[expose] public section

namespace QatlibQuantumCircuits.DirectTheory25

/-- A common gauge conjugation passes through every depth power of a transfer operator. -/
theorem gauge_power {A : Type*} [Monoid A] (g : Aˣ) (transfer : A) (depth : ℕ) :
    (((g : A) * transfer) * (g⁻¹ : Aˣ)) ^ depth =
      (g : A) * transfer ^ depth * (g⁻¹ : Aˣ) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [pow_succ, ih, pow_succ]
    simp [mul_assoc]

/-- The trace of the finite transfer power is independent of the gauge. -/
theorem trace_gauge_power {V : Type*} [Fintype V] [DecidableEq V]
    (g : (Matrix V V ℂ)ˣ) (transfer : Matrix V V ℂ) (depth : ℕ) :
    ((((g : Matrix V V ℂ) * transfer) * (g⁻¹ : (Matrix V V ℂ)ˣ)) ^ depth).trace =
      (transfer ^ depth).trace := by
  rw [gauge_power, Matrix.trace_mul_cycle]
  simp

end QatlibQuantumCircuits.DirectTheory25
