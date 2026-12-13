module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.Ring

/-! # A finite-depth perturbation bound for contraction powers

Kong, arXiv:2111.10357v1, §2.2, the matrix exponential model and perturbation estimate.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CompactRb21

/-- Replacing a contraction by a nearby contraction changes its depth
power by at most depth times the single-step distance. -/
theorem contraction_powers_distance {A : Type*} [NormedRing A] [NormOneClass A]
    (ideal actual : A) (hi : ‖ideal‖ ≤ 1) (ha : ‖actual‖ ≤ 1) (depth : ℕ) :
    ‖actual ^ depth - ideal ^ depth‖ ≤ (depth : ℝ) * ‖actual - ideal‖ := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have split : actual ^ depth * actual - ideal ^ depth * ideal =
        (actual ^ depth - ideal ^ depth) * actual + ideal ^ depth * (actual - ideal) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [split]
    have idealPower : ‖ideal ^ depth‖ ≤ 1 :=
      (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hi)
    calc
      _ ≤ ‖(actual ^ depth - ideal ^ depth) * actual‖ + ‖ideal ^ depth * (actual - ideal)‖ :=
        norm_add_le _ _
      _ ≤ ‖actual ^ depth - ideal ^ depth‖ + ‖actual - ideal‖ :=
        add_le_add
          ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ha))
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) idealPower))
      _ ≤ (depth : ℝ) * ‖actual - ideal‖ + ‖actual - ideal‖ := add_le_add ih le_rfl
      _ = _ := by ring

end QatlibQuantumCircuits.CompactRb21
