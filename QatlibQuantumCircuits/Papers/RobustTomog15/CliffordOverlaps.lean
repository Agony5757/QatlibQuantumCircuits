module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring

/-! # Combining Clifford overlaps in randomized benchmarking tomography

Johnson and collaborators, arXiv:1505.06686v1, Eqs. (4) and (8).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RobustTomog15

open scoped Matrix

/-- The source's three coefficients for the target rotation combine the three
individual Clifford overlaps with exactly the same weights. -/
theorem target_overlap {V : Type*} [Fintype V]
    (E C₁ C₅ C₆ : Matrix V V ℝ) :
    ((((1 + Real.sqrt 3) / 3) • C₁ + (1 / 3 : ℝ) • C₅ +
      ((1 - Real.sqrt 3) / 3) • C₆)ᵀ * E).trace =
        ((1 + Real.sqrt 3) / 3) * (C₁ᵀ * E).trace + (1 / 3) * (C₅ᵀ * E).trace +
          ((1 - Real.sqrt 3) / 3) * (C₆ᵀ * E).trace := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- Inverting the decay-rate relation recovers each Clifford overlap. -/
theorem overlap_from_decay (d overlap : ℝ) (h : d ^ 2 - 1 ≠ 0) :
    1 + (d ^ 2 - 1) * ((overlap - 1) / (d ^ 2 - 1)) = overlap := by
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]
  ring

end QatlibQuantumCircuits.RobustTomog15
