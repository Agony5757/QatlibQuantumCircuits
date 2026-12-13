module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.Abel

/-! # An ordered first-order perturbation step and its quadratic remainder

Magesan, Gambetta and Emerson, arXiv:1009.3639v1, Eqs. (11) and (18).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RobustRb10

/-- The exact two-gate expansion retains the order of the two operators
in each first-order term and in the quadratic remainder. -/
theorem ordered_first_order {A : Type*} [Ring A] (a b δa δb : A) :
    (a + δa) * (b + δb) - (a * b + δa * b + a * δb) = δa * δb := by
  simp only [add_mul, mul_add]
  abel

/-- In a normed algebra the two-gate remainder is bounded by the product
of the norms of the two perturbations. -/
theorem ordered_remainder_norm {A : Type*} [NormedRing A] (a b δa δb : A) :
    ‖(a + δa) * (b + δb) - (a * b + δa * b + a * δb)‖ ≤ ‖δa‖ * ‖δb‖ := by
  rw [ordered_first_order]
  exact norm_mul_le _ _

end QatlibQuantumCircuits.RobustRb10
