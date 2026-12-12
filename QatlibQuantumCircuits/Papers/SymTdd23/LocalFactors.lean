module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! # Pointwise normalization of symbolic decision edges

Hong et al., arXiv:2308.00440v1, §III.C and Lemma 1. The procedure
extracts the first nonzero symbolic weight separately at each assignment.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SymTdd23

variable {K : Type*} [Field K] [DecidableEq K]

/-- The extracted weight and the two outgoing residual weights at one assignment. -/
def normalize (low high : K) : K × K × K :=
  if low = 0 then
    if high = 0 then (0, 0, 0) else (high, 0, 1)
  else (low, 1, high / low)

/-- The extracted factor reconstructs both inputs and is nonzero
exactly when either input is nonzero. -/
theorem normalize_reconstruct (low high : K) :
    let (factor, left, right) := normalize low high
    factor * left = low ∧ factor * right = high ∧
      (factor ≠ 0 ↔ low ≠ 0 ∨ high ≠ 0) := by
  by_cases hl : low = 0
  · by_cases hh : high = 0 <;> simp [normalize, hl, hh]
  · simp [normalize, hl, mul_div_cancel₀]

/-- Scaling both weights by a common nonzero weight scales the extracted
factor and leaves the residual weights unchanged. -/
theorem normalize_scale (scale low high : K) (nonzero : scale ≠ 0) :
    let (factor, left, right) := normalize low high
    normalize (scale * low) (scale * high) = (scale * factor, left, right) := by
  by_cases hl : low = 0
  · by_cases hh : high = 0 <;> simp [normalize, hl, hh, nonzero]
  · simp [normalize, hl, nonzero, mul_div_mul_left _ _ nonzero]

/-- The common-weight scaling rule also allows a zero scale where both
original weights vanish. Applied at each assignment, this is the
support-inclusion premise of the symbolic normalization rule. -/
theorem normalize_scale_of_support (scale low high : K)
    (support : scale = 0 → low = 0 ∧ high = 0) :
    let (factor, left, right) := normalize low high
    normalize (scale * low) (scale * high) = (scale * factor, left, right) := by
  by_cases hs : scale = 0
  · obtain ⟨hl, hh⟩ := support hs
    simp [normalize, hs, hl, hh]
  · exact normalize_scale scale low high hs

end QatlibQuantumCircuits.SymTdd23
