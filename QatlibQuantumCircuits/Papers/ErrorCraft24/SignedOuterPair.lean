module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-! # A signed pair in the error-crafting mixture

The error-crafting study arXiv:2405.15565v2, Appendix S7.A, Eq. (S43).
In the real coordinates of the magic basis, each term of the mixture is an
outer product. An ideal symmetric pair cancels its two cross terms.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ErrorCraft24

/-- Real rank-one matrix formed by the outer product of one coordinate vector. -/
def outer {ι : Type*} (coordinates : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => coordinates i * coordinates j

/-- Averaging the plus and minus shifts removes every cross term. -/
theorem signed_pair_average {ι : Type*} (base shift : ι → ℝ) :
    (1 / 2 : ℝ) • (outer (base + shift) + outer (base - shift)) =
      outer base + outer shift := by
  ext i j
  change (1 / 2 : ℝ) * ((base i + shift i) * (base j + shift j) +
    (base i - shift i) * (base j - shift j)) = base i * base j + shift i * shift j
  ring

/-- For base and shift supported on individual coordinates, the symmetric
pair has zero off-diagonal entries in the source's mixture. -/
theorem axis_pair_offDiagonal {ι : Type*} [DecidableEq ι] (a b i j : ι)
    (base shift : ℝ) (off : i ≠ j) :
    let u := fun k => if k = a then base else 0
    let v := fun k => if k = b then shift else 0
    ((1 / 2 : ℝ) • (outer (u + v) + outer (u - v))) i j = 0 := by
  dsimp only
  rw [signed_pair_average]
  change (if i = a then base else 0) * (if j = a then base else 0) +
    (if i = b then shift else 0) * (if j = b then shift else 0) = 0
  have isolated (axis : ι) (amplitude : ℝ) :
      (if i = axis then amplitude else 0) * (if j = axis then amplitude else 0) = 0 := by
    split
    next h =>
      have other : j ≠ axis := fun eq => off (h.trans eq.symm)
      simp [other]
    next => simp
  rw [isolated a base, isolated b shift, zero_add]

end QatlibQuantumCircuits.ErrorCraft24
