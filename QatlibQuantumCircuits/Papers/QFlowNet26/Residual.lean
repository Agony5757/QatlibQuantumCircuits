module

public import Mathlib.Algebra.Group.Basic

/-! # The residual state for exact unitary search

Koo, Cha and Lee, arXiv:2603.03045v2, §III.A–C, Figures 1–2.
Group multiplication represents the underlying unitary composition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QFlowNet26

/-- Product of the target and the inverse of the circuit synthesized so far. -/
def residual {G : Type*} [Group G] (target candidate : G) : G :=
  target * candidate⁻¹

/-- The identity residual is equivalent to exact agreement of the current
circuit with its target. -/
theorem residual_one_iff {G : Type*} [Group G] (target candidate : G) :
    residual target candidate = 1 ↔ target = candidate := by
  exact mul_inv_eq_one

/-- Appending a gate in execution order multiplies the residual on the right
by the inverse gate. -/
theorem residual_step {G : Type*} [Group G] (target candidate gate : G) :
    residual target (gate * candidate) = residual target candidate * gate⁻¹ := by
  simp [residual, mul_inv_rev, mul_assoc]

end QatlibQuantumCircuits.QFlowNet26
