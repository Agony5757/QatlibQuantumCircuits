module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Linarith

/-! # Loss of polar form in T-phase commutation

Sutcliffe and Kissinger, arXiv:2403.06777v3, Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParamRewrite25

/-- The phases obtained when a fixed T phase passes the parameterized pi correction. -/
noncomputable def transformedPhase (bit : Bool) : ℝ :=
  if bit then -(Real.pi / 4) else Real.pi / 4

/-- No phase shift makes the two real angles into a polar pair. -/
theorem transformed_not_polar (a : ℝ) :
    Set.range transformedPhase ≠ {a, a + Real.pi} := by
  intro equality
  have pos : Real.pi / 4 ∈ Set.range transformedPhase := ⟨false, rfl⟩
  have neg : -(Real.pi / 4) ∈ Set.range transformedPhase := ⟨true, rfl⟩
  rw [equality, Set.mem_insert_iff, Set.mem_singleton_iff] at pos neg
  rcases pos with hp | hp <;> rcases neg with hn | hn <;> linarith [Real.pi_pos]

/-- Even allowing full turns, the angle difference is never congruent to pi. -/
theorem transformed_difference_not_pi (turn : ℤ) :
    transformedPhase false - transformedPhase true ≠ Real.pi + (turn : ℝ) * (2 * Real.pi) := by
  intro eq
  have difference : Real.pi * ((1 : ℝ) / 2) = Real.pi * (1 + 2 * (turn : ℝ)) := by
    simp only [transformedPhase, Bool.false_eq_true, ite_false, ite_true] at eq
    linarith
  have h := mul_left_cancel₀ Real.pi_ne_zero difference
  have lower : (-1 : ℝ) < turn := by linarith
  have upper : (turn : ℝ) < 0 := by linarith
  have a : (-1 : ℤ) < turn := by exact_mod_cast lower
  have b : turn < 0 := by exact_mod_cast upper
  omega

end QatlibQuantumCircuits.ParamRewrite25
