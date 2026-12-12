module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Orthogonality of the GHZ basis used for dense coding

Hillebrand, arXiv:1210.0650v1, §§3.1–3.4 and Eq. (11).
The two complemented bit strings carry a relative sign.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GhzCoding12

open scoped BigOperators

/-- The eight GHZ vectors before the common normalization by the
square root of two. The first argument chooses their relative sign. -/
def ghz (minus a b : Bool) (label : Bool × Bool × Bool) : ℝ :=
  if label = (false, a, b) then 1
  else if label = (true, !a, !b) then if minus then -1 else 1
  else 0

/-- The eight representatives have pairwise inner product zero and
squared norm two. -/
theorem ghz_inner_unnormalized (s a b t c d : Bool) :
    (∑ label, ghz s a b label * ghz t c d label) =
      if (s, a, b) = (t, c, d) then 2 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases s <;> cases t <;>
    norm_num [Fintype.sum_prod_type, ghz]

/-- Divide the GHZ vector by the square root of two. -/
noncomputable def normalizedGhz (minus a b : Bool) (label : Bool × Bool × Bool) : ℝ :=
  (Real.sqrt 2)⁻¹ * ghz minus a b label

/-- The three-bit labels encode orthonormal GHZ states, so the states
are distinguishable by the GHZ basis measurement. -/
theorem ghz_inner_normalized (s a b t c d : Bool) :
    (∑ label, normalizedGhz s a b label * normalizedGhz t c d label) =
      if (s, a, b) = (t, c, d) then 1 else 0 := by
  have square : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]
  calc
    _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
        (∑ label, ghz s a b label * ghz t c d label) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro label _
      unfold normalizedGhz
      ring
    _ = _ := by
      rw [square, ghz_inner_unnormalized]
      split <;> norm_num

end QatlibQuantumCircuits.GhzCoding12
