module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Balanced populations for the collective coupling factor

arXiv:1307.0963v2, introductory binary-condensate Rabi frequency model.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RydbergMemory13

/-- The collective factor is the square root of the product of nonnegative
populations. At fixed total the balanced partition maximizes it. -/
theorem coupling_le_half_total (up down : ℝ) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    Real.sqrt (up * down) ≤ (up + down) / 2 := by
  have ht : 0 ≤ (up + down) / 2 := by positivity
  have hs := Real.sq_sqrt (mul_nonneg hu hd)
  have hdiff := sq_nonneg (up - down)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) ht).1
  nlinarith

/-- Equal populations attain the bound exactly. -/
theorem balanced_coupling (n : ℝ) (hn : 0 ≤ n) :
    Real.sqrt ((n / 2) * (n / 2)) = n / 2 := by
  rw [← pow_two, Real.sqrt_sq (by positivity)]

end QatlibQuantumCircuits.RydbergMemory13
