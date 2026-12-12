module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Centering and the trace-one purity identity

Chandrashekar, Das and Paul, arXiv:2410.20528v2, §II.A, Eqs. (1)–(2).
-/

@[expose] public section

namespace QatlibQuantumCircuits.VariantsUrb24

open scoped Matrix

/-- Subtracting the normalized identity makes any trace-one matrix traceless. -/
theorem centered_trace_zero {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ρ : Matrix V V ℂ) (hρ : ρ.trace = 1) :
    (ρ - (Fintype.card V : ℂ)⁻¹ • (1 : Matrix V V ℂ)).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, hρ, Matrix.trace_one, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

/-- For a trace-one state, removing the uniform component subtracts precisely
the reciprocal dimension from the squared trace overlap. -/
theorem centered_purity {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ρ : Matrix V V ℂ) (hρ : ρ.trace = 1) :
    ((ρ - (Fintype.card V : ℂ)⁻¹ • (1 : Matrix V V ℂ)) *
      (ρ - (Fintype.card V : ℂ)⁻¹ • (1 : Matrix V V ℂ))).trace =
      (ρ * ρ).trace - (Fintype.card V : ℂ)⁻¹ := by
  have h : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, hρ, smul_eq_mul]
  field_simp
  ring

end QatlibQuantumCircuits.VariantsUrb24
