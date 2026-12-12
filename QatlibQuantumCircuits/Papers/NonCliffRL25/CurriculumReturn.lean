module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Return bounds in the reverse-construction curriculum

Kremer, Javadi-Abhari and Mukhopadhyay, arXiv:2509.21709v2, §4.2.2, Eq. (13).
The natural-number parameter counts nonterminal actions before the final outcome.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NonCliffRL25

/-- The undiscounted return from the stated terminal reward and uniform charge. -/
noncomputable def episodeReturn (cap nonterminal : ℕ) (success : Bool) : ℝ :=
  (if success then 1 else -(1 / 2)) - (nonterminal : ℝ) / (2 * (cap : ℝ))

private theorem normalized_charge_bounds (cap nonterminal : ℕ) (within : nonterminal < cap) :
    0 ≤ (nonterminal : ℝ) / (2 * (cap : ℝ)) ∧
      (nonterminal : ℝ) / (2 * (cap : ℝ)) < 1 / 2 := by
  have capPos : (0 : ℝ) < cap := by exact_mod_cast Nat.zero_lt_of_lt within
  have below : (nonterminal : ℝ) < cap := by exact_mod_cast within
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

/-- A completed success has return in the half-open interval specified in
the source. -/
theorem success_bounds (cap actions : ℕ) (within : actions < cap) :
    1 / 2 < episodeReturn cap actions true ∧ episodeReturn cap actions true ≤ 1 := by
  obtain ⟨nonnegative, below⟩ := normalized_charge_bounds cap actions within
  change 1 / 2 < 1 - (actions : ℝ) / (2 * (cap : ℝ)) ∧
    1 - (actions : ℝ) / (2 * (cap : ℝ)) ≤ 1
  exact ⟨by linarith, by linarith⟩

/-- A completed failure has negative return with the source's lower bound. -/
theorem failure_bounds (cap actions : ℕ) (within : actions < cap) :
    -1 ≤ episodeReturn cap actions false ∧ episodeReturn cap actions false ≤ -(1 / 2) := by
  obtain ⟨nonnegative, below⟩ := normalized_charge_bounds cap actions within
  simp [episodeReturn]
  constructor <;> linarith

/-- Successful eligible episodes strictly outrank unsuccessful eligible episodes. -/
theorem success_outscores_failure (cap won lost : ℕ) (w : won < cap) (l : lost < cap) :
    episodeReturn cap lost false < episodeReturn cap won true := by
  have low := (failure_bounds cap lost l).2
  have high := (success_bounds cap won w).1
  linarith

end QatlibQuantumCircuits.NonCliffRL25
