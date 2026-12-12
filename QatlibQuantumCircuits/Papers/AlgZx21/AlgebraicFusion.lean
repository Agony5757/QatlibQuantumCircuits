module

public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider
import Mathlib.Data.Fintype.BigOperators

/-! # Algebraic fusion of green spiders

Wang, arXiv:1911.06752v3, Table 1 and the algebraic ZX interpretation
in §2. The coefficient on the all-one basis vector multiplies under
composition along one common wire.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AlgZx21

open Zx Matrix

/-- Contracting two green spiders along one wire multiplies their
algebraic coefficients, including when either external boundary is empty. -/
theorem algebraic_fusion {R : Type*} [CommSemiring R] (n m : ℕ) (a b : R) :
    fromWire m b * toWire n a = green n m (a * b) := by
  ext row col
  simp [Matrix.mul_apply, fromWire, toWire, green,
    mul_assoc, mul_left_comm, mul_comm, add_comm]

end QatlibQuantumCircuits.AlgZx21
