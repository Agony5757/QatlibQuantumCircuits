module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! # Correcting phase-only coherent offsets in the five-gate sequence

Wang et al., arXiv:2211.00365v2, Eq. (2) and the phase-only case
of the universality analysis.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CoherentEuler22

/-- In the phase-only error model, the endpoint Z rotations of the two faulty X
gates merge into the three available Z angles. -/
theorem merge_phase_offsets {G : Type*} [Group G] (Z : ℝ → G)
    (compose : ∀ x y : ℝ, Z (x + y) = Z x * Z y) (X : G)
    (a b c p q : ℝ) :
    Z a * (Z p * X * Z q) * Z b * (Z p * X * Z q) * Z c =
      Z (a + p) * X * Z (q + b + p) * X * Z (q + c) := by
  simp only [compose, mul_assoc]

/-- Subtracting the compiled offsets realizes every ideal word from the same
phase-only faulty X pulses. -/
theorem correct_phase_offsets {G : Type*} [Group G] (Z : ℝ → G)
    (compose : ∀ x y : ℝ, Z (x + y) = Z x * Z y) (X : G)
    (a b c p q : ℝ) :
    Z (a - p) * (Z p * X * Z q) * Z (b - q - p) * (Z p * X * Z q) * Z (c - q) =
      Z a * X * Z b * X * Z c := by
  rw [merge_phase_offsets Z compose, sub_add_cancel,
    show q + (b - q - p) + p = b by abel, show q + (c - q) = c by abel]

end QatlibQuantumCircuits.CoherentEuler22
