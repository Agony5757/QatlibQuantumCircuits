module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Sine-degree reduction in the trigonometric representation

Hong, Huang, Chien, Feng, Hsieh, Li and Ying, arXiv:2404.18456v1, §III and Theorem 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParamEquiv24

/-- Multiplying expressions linear in sine reduces to another sine-linear expression with
coefficients formed using cosine. -/
theorem reduce_sine_product (θ a b c d : ℝ) :
    (a + b * Real.sin θ) * (c + d * Real.sin θ) =
      a * c + b * d * (1 - Real.cos θ ^ 2) + (a * d + b * c) * Real.sin θ := by
  linear_combination b * d * (Real.sin_sq_add_cos_sq θ)

/-- Values at opposite angles determine the evaluated sine-linear coefficients if sine is
nonzero. -/
theorem reflection_determines_coefficients {θ a b c d : ℝ} (hs : Real.sin θ ≠ 0)
    (hpos : a + b * Real.sin θ = c + d * Real.sin θ)
    (hneg : a + b * Real.sin (-θ) = c + d * Real.sin (-θ)) : a = c ∧ b = d := by
  rw [Real.sin_neg] at hneg
  have hconst : a = c := by linear_combination (hpos + hneg) / 2
  have hlinear : (b - d) * Real.sin θ = 0 := by linear_combination (hpos - hneg) / 2
  exact ⟨hconst, sub_eq_zero.mp ((mul_eq_zero.mp hlinear).resolve_right hs)⟩

end QatlibQuantumCircuits.ParamEquiv24
