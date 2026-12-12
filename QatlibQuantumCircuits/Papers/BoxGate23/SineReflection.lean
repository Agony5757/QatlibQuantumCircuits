module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflection selection rule for the box-basis overlap

Gautam, arXiv:2304.03967v3, Eq. (13) and the displayed triple sine coefficient.
The exact triple-sine coefficient, prior to numerical discretization,
is zero when the three frequency indices have even sum.
-/

@[expose] public section

open scoped Interval

namespace QatlibQuantumCircuits.BoxGate23

/-- Product of the three box-basis functions in the exact coefficient. -/
noncomputable def overlap (n m p : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * Real.pi * x) *
    Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((p : ℝ) * Real.pi * x)

private theorem sine_reflect (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi * (1 - x)) =
      (-1 : ℝ) ^ (n + 1) * Real.sin ((n : ℝ) * Real.pi * x) := by
  rw [mul_sub, mul_one, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

/-- At even sum of indices, reflection in the midpoint negates the integrand. -/
theorem overlap_reflect (n m p : ℕ) (parity : Even (n + m + p)) (x : ℝ) :
    overlap n m p (1 - x) = -overlap n m p x := by
  obtain ⟨k, hk⟩ := parity
  have exponents : (n + 1) + (m + 1) + (p + 1) = 2 * (k + 1) + 1 := by omega
  calc
    _ = (-1 : ℝ) ^ ((n + 1) + (m + 1) + (p + 1)) * overlap n m p x := by
      unfold overlap
      rw [sine_reflect, sine_reflect, sine_reflect]
      simp only [pow_add]
      ring
    _ = _ := by rw [exponents, pow_add, pow_mul]; norm_num

/-- The exact coupling coefficient vanishes in the even-sum case. -/
theorem even_triple_coefficient_zero (n m p : ℕ) (parity : Even (n + m + p)) :
    2 * (∫ x in (0 : ℝ)..1, overlap n m p x) = 0 := by
  have reflected : (∫ x in (0 : ℝ)..1, overlap n m p (1 - x)) =
      ∫ x in (0 : ℝ)..1, overlap n m p x := by
    simp [intervalIntegral.integral_comp_sub_left]
  simp_rw [overlap_reflect n m p parity] at reflected
  rw [intervalIntegral.integral_neg] at reflected
  linarith

end QatlibQuantumCircuits.BoxGate23
