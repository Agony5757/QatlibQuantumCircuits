module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! # Orthogonal loading rotation for probabilistic quantum memory

arXiv:2011.07977v1, §2, Eq. (8).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ContQram20

/-- The real two-amplitude update in the active branch of the controlled rotation. -/
noncomputable def rotate (q : ℝ) (a b : ℝ) : ℝ × ℝ :=
  let c := Real.sqrt ((q - 1) / q)
  let s := Real.sqrt (1 / q)
  (c * a + s * b, -s * a + c * b)

/-- On the source parameter range, applying the loading rotation
preserves the full squared amplitude on its two real coordinates. -/
theorem rotation_preserves_mass (q a b : ℝ) (hq : 1 ≤ q) :
    (rotate q a b).1 ^ 2 + (rotate q a b).2 ^ 2 = a ^ 2 + b ^ 2 := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hc : 0 ≤ (q - 1) / q := div_nonneg (sub_nonneg.mpr hq) hp.le
  have hs : 0 ≤ 1 / q := by positivity
  have h : Real.sqrt ((q - 1) / q) ^ 2 + Real.sqrt (1 / q) ^ 2 = 1 := by
    rw [Real.sq_sqrt hc, Real.sq_sqrt hs]
    field_simp [hp.ne']
    ring
  unfold rotate
  dsimp
  linear_combination (a ^ 2 + b ^ 2) * h

/-- The clean first basis input has explicit squared amplitude in the
second coordinate, whose sign is fixed by the source rotation. -/
theorem second_branch_weight (q : ℝ) (hq : 0 < q) :
    (rotate q 1 0).2 ^ 2 = 1 / q := by
  simp only [rotate, mul_one, mul_zero, add_zero, neg_sq]
  exact Real.sq_sqrt (div_nonneg zero_le_one hq.le)

end QatlibQuantumCircuits.ContQram20
