module

public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A full phase rotation preserves green spider semantics

Backens, Perdrix and Wang, arXiv:1709.08903v6, Theorem 2.8 and
Corollary 2.9. The statement here is the exact matrix identity for the
semantic effect of a full rotation, including arbitrary boundary arities.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MinStabZx20

/-- The green matrix at a given angle is unchanged by adding one full
rotation to the angle. -/
theorem green_periodic (n m : ℕ) (angle : ℝ) :
    Zx.green n m (Complex.exp (((angle + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
      Zx.green n m (Complex.exp ((angle : ℂ) * Complex.I)) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end QatlibQuantumCircuits.MinStabZx20
