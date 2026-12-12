module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Correcting a retained binary readout in the atom-array benchmark

Nikolov and collaborators, arXiv:2301.10510v3, Fig. 3 and the discussion of conditional readout.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AtomArrayRb23

/-- Dividing the retained bright mass by the nonzero survival mass recovers
the binary readout conditioned on survival. -/
theorem conditional_bright (survival bright : ℝ) (h : survival ≠ 0) :
    survival * bright / survival = bright := mul_div_cancel_left₀ _ h

/-- In the binary conditional readout model, accounting for both classification
errors gives the inferred bright-state population. -/
theorem correct_conditional_binary (population falsePositive falseNegative : ℝ)
    (h : 1 - falsePositive - falseNegative ≠ 0) :
    ((1 - falseNegative) * population + falsePositive * (1 - population) -
      falsePositive) / (1 - falsePositive - falseNegative) = population := by
  field_simp
  ring

end QatlibQuantumCircuits.AtomArrayRb23
