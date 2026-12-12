module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! # Reducing powers of the Clifford+T phase

Jeandel, Perdrix and Vilmart, arXiv:1705.11151v2, §5.1.
The source uses the four powers of the eighth root as coefficients over
the ring of dyadic rationals.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CliffordZx18

/-- The complex phase of the T gate. -/
noncomputable def omega : ℂ := Complex.exp ((Real.pi : ℂ) / 4 * Complex.I)

/-- The fourth power of the T phase is minus one. -/
theorem omega_pow_four : omega ^ 4 = -1 := by
  rw [omega, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- Any nonnegative power reduces to one of the four powers in the
dyadic generating set, with a coefficient in {-1, 1}. -/
theorem omega_pow_reduce (n : ℕ) :
    omega ^ n = (-1 : ℂ) ^ (n / 4) * omega ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, omega_pow_four]

end QatlibQuantumCircuits.CliffordZx18
