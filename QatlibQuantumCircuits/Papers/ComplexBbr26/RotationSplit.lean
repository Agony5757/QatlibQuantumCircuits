module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-! Angle precomputation and the exact two-branch probability split. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.ComplexBbr26

/-- Precomputed angle for the right-subtree weight, with the zero-weight convention. -/
noncomputable def angle (left right : ℝ) : ℝ :=
  if 0 < left + right then 2 * Real.arcsin (Real.sqrt (right / (left + right))) else 0

/-- Cosine and sine of half the precomputed angle give the complete two-branch real magnitude
vector whenever the total weight is positive. -/
theorem rotation_split (left right : ℝ) (hl : 0 ≤ left) (hr : 0 ≤ right) (ht : 0 < left + right) :
    Real.cos (angle left right / 2) = Real.sqrt (left / (left + right)) ∧
      Real.sin (angle left right / 2) = Real.sqrt (right / (left + right)) := by
  have hratio : 0 ≤ right / (left + right) := div_nonneg hr ht.le
  have hle : right / (left + right) ≤ 1 := (div_le_one ht).mpr (by linarith)
  have half : angle left right / 2 = Real.arcsin (Real.sqrt (right / (left + right))) := by
    simp [angle, ht]
  rw [half, Real.cos_arcsin, Real.sq_sqrt hratio]
  constructor
  · congr 1
    field_simp
    ring
  · apply Real.sin_arcsin
    · have hs := Real.sqrt_nonneg (right / (left + right))
      linarith
    · calc
        Real.sqrt (right / (left + right)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
        _ = 1 := Real.sqrt_one

/-- Multiplying the squared amplitudes by the parent weight gives the exact child weights,
including the all-zero branch. -/
theorem weighted_probabilities (left right : ℝ) (hl : 0 ≤ left) (hr : 0 ≤ right) :
    (left + right) * Real.cos (angle left right / 2) ^ 2 = left ∧
      (left + right) * Real.sin (angle left right / 2) ^ 2 = right := by
  by_cases ht : 0 < left + right
  · obtain ⟨hc, hs⟩ := rotation_split left right hl hr ht
    rw [hc, hs, Real.sq_sqrt (div_nonneg hl ht.le), Real.sq_sqrt (div_nonneg hr ht.le)]
    constructor <;> field_simp
  · have hleft : left = 0 := by linarith
    have hright : right = 0 := by linarith
    simp [hleft, hright]

end QatlibQuantumCircuits.ComplexBbr26
