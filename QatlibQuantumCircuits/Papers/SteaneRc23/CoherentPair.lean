module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NoncommRing

/-! # Cancellation of the coherent cross terms under sign reversal

Jain, Iyer, Bartlett and Emerson, arXiv:2303.06846v1, §II A, Eq. (1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SteaneRc23

/-- In a sign-paired rotation twirl, expanding the two conjugations cancels
the coherent mixed terms. The equality clears the common denominator two. -/
theorem coherent_pair_sum {A : Type*} [Ring A] (even odd state : A) :
    (even + odd) * state * (even - odd) + (even - odd) * state * (even + odd) =
      (even * state * even - odd * state * odd) + (even * state * even - odd * state * odd) := by
  noncomm_ring

/-- The two rotation probabilities from the surviving terms form a normalized pair. -/
theorem rotation_weights (θ : ℝ) :
    0 ≤ Real.cos θ ^ 2 ∧ 0 ≤ Real.sin θ ^ 2 ∧ Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
  exact ⟨sq_nonneg _, sq_nonneg _, Real.cos_sq_add_sin_sq θ⟩

end QatlibQuantumCircuits.SteaneRc23
