module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Weighted cyclic paths in the computational-basis encoding

Zak, Mei, Lagniez and Laarman, arXiv:2508.00416v2, Theorem 5,
Eq. (5), and Appendix A.1. Matrix entries stand for transition weights.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ModelCount25

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Sum the weights of closed computational-basis paths through two transition matrices. -/
def closedWeight (A B : Matrix ι ι ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * B j i

/-- The weighted sum over closed paths agrees with the trace of the corresponding composition. -/
theorem closedWeight_eq_trace (A B : Matrix ι ι ℂ) :
    closedWeight A B = Matrix.trace (A * B) := by
  simp only [closedWeight, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Choosing an identity closure yields the trace of the circuit transition matrix itself. -/
theorem identity_closure [DecidableEq ι] (A : Matrix ι ι ℂ) :
    closedWeight A 1 = Matrix.trace A := by
  rw [closedWeight_eq_trace, mul_one]

end QatlibQuantumCircuits.ModelCount25
