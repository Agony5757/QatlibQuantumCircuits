module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Recovering the count fraction from normalized amplitudes

De Beaudrap, Kissinger and van de Wetering, arXiv:2202.09194v1,
§3.2, Eq. (8). The reduction encodes a satisfying fraction and its
complement in two real amplitudes.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxExtraction22

/-- The normalized pair of complementary amplitudes. -/
noncomputable def normalizedCounts (fraction : ℝ) : ℝ × ℝ :=
  let scale := Real.sqrt ((1 - fraction) ^ 2 + fraction ^ 2)
  ((1 - fraction) / scale, fraction / scale)

/-- The normalized amplitude pair determines the original fraction by
dividing the second amplitude by their sum. -/
theorem recover_fraction (fraction : ℝ) :
    (normalizedCounts fraction).2 /
      ((normalizedCounts fraction).1 + (normalizedCounts fraction).2) = fraction := by
  let scale := Real.sqrt ((1 - fraction) ^ 2 + fraction ^ 2)
  have positive : 0 < scale := by
    apply Real.sqrt_pos_of_pos
    nlinarith [sq_nonneg (fraction - 1 / 2)]
  change (fraction / scale) / ((1 - fraction) / scale + fraction / scale) = fraction
  rw [← add_div]
  have combined : 1 - fraction + fraction = 1 := by ring
  rw [combined]
  field_simp

/-- Different fractions produce distinct normalized pairs. -/
theorem normalizedCounts_injective : Function.Injective normalizedCounts := by
  intro x y same
  have ratio := congrArg (fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) same
  simpa only [recover_fraction] using ratio

end QatlibQuantumCircuits.ZxExtraction22
