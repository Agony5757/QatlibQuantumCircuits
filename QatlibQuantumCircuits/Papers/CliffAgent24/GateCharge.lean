module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Card

/-! # The gate-charge objective

Rietsch et al., arXiv:2404.14865v4, §V(a), reward for adding a gate
and zero terminal reward. The sum models the undiscounted charge.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.CliffAgent24

/-- Unit charge for each eligible gate action and zero reward at termination. -/
def gateReturn (chargedGates : ℕ) : ℤ :=
  (∑ _ : Fin chargedGates, (-1 : ℤ)) + 0

/-- The undiscounted gate-charge return is minus the number of charged gates. -/
theorem gateReturn_eq (chargedGates : ℕ) : gateReturn chargedGates = -(chargedGates : ℤ) := by
  simp [gateReturn]

/-- The gate-charge objective strictly prefers fewer charged gates. -/
theorem gateReturn_lt_iff (first second : ℕ) :
    gateReturn first < gateReturn second ↔ second < first := by
  simp only [gateReturn_eq]
  omega

end QatlibQuantumCircuits.CliffAgent24
