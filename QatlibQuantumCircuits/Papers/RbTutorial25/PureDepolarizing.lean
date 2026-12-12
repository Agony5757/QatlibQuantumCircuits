module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Pure-state fidelity of the depolarizing channel

Silva and Greplova, arXiv:2410.08683v2, §1.2, Eq. (13).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RbTutorial25

open scoped Matrix

/-- The trace overlap is independent of the chosen trace-one idempotent in the
depolarizing model, with dimension equal to the cardinality of the finite basis. -/
theorem depolarizing_projector_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (idempotent : P * P = P) (unitTrace : P.trace = 1) (p : ℂ) :
    ((p • P + ((1 - p) / (Fintype.card V : ℂ)) • (1 : Matrix V V ℂ)) * P).trace =
      p + (1 - p) / (Fintype.card V : ℂ) := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, idempotent, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, unitTrace]
  simp

end QatlibQuantumCircuits.RbTutorial25
