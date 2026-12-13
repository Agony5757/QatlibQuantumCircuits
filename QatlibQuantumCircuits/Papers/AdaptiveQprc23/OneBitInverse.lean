module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Exact one-bit quasi-probability readout correction

Hashim and collaborators, arXiv:2312.14139v5, §III, Eqs. (9)–(11).
-/

@[expose] public section

namespace QatlibQuantumCircuits.AdaptiveQprc23

/-- XOR convolution on one bit, indexed by the zero and one outcomes. -/
noncomputable def xorMix (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- The specialized first-order quasi-probability kernel. -/
noncomputable def correction (p : ℝ) : ℝ × ℝ :=
  (p / (2 * p - 1), -(1 - p) / (2 * p - 1))

/-- In one bit, the kernel exactly recovers both original coordinates
when the readout has nonzero bit contrast. -/
theorem correct_readout (p a b : ℝ) (hp : 2 * p - 1 ≠ 0) :
    xorMix (correction p) (xorMix (p, 1 - p) (a, b)) = (a, b) := by
  simp only [xorMix, correction, Prod.mk.injEq]
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hp).2
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hp).2
    ring

/-- Balanced bit noise erases the distinction between the two inputs. -/
theorem balanced_readout (a b : ℝ) :
    xorMix (1 / 2, 1 / 2) (a, b) = ((a + b) / 2, (a + b) / 2) := by
  simp only [xorMix, Prod.mk.injEq]
  constructor <;> ring

end QatlibQuantumCircuits.AdaptiveQprc23
