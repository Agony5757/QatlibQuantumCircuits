module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Process overlaps and average gate error

Chow and collaborators, arXiv:0811.4387v1, process-matrix discussion following Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SolidQubit08

open scoped Matrix

/-- For two pure process coefficient columns, the process-matrix trace overlap
is the product of their two mutually conjugated overlaps. -/
theorem pure_process_overlap {V : Type*} [Fintype V] (ideal actual : V → ℂ) :
    (Matrix.vecMulVec ideal (star ideal) * Matrix.vecMulVec actual (star actual)).trace =
      (star ideal ⬝ᵥ actual) * star (star ideal ⬝ᵥ actual) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ideal (star actual), Matrix.star_dotProduct actual ideal]

/-- The average gate error is the process error scaled by dimension over
dimension plus one, with the same normalization as the source relation. -/
theorem average_error_from_process_error (dimension processFidelity : ℝ)
    (h : dimension + 1 ≠ 0) :
    1 - (dimension * processFidelity + 1) / (1 + dimension) =
      dimension / (dimension + 1) * (1 - processFidelity) := by
  rw [add_comm 1 dimension]
  field_simp
  ring

end QatlibQuantumCircuits.SolidQubit08
