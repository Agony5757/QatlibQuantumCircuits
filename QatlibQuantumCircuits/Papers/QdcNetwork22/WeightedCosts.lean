module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Weighted space, time and privacy costs

arXiv:2207.14336v3, Appendix A, Eq. (A3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QdcNetwork22

/-- The source's linear approximation to the architecture cost. -/
noncomputable def cost (wt ws wp time space privacy : ℝ) : ℝ :=
  wt * time + ws * space + wp * privacy

/-- An architecture improving all three resource coordinates has no
larger linear cost for any nonnegative weights. -/
theorem resource_dominance (wt ws wp t s p t' s' p' : ℝ)
    (ht : 0 ≤ wt) (hs : 0 ≤ ws) (hp : 0 ≤ wp)
    (time : t ≤ t') (space : s ≤ s') (privacy : p ≤ p') :
    cost wt ws wp t s p ≤ cost wt ws wp t' s' p' := by
  unfold cost
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left time ht)
    (mul_le_mul_of_nonneg_left space hs)) (mul_le_mul_of_nonneg_left privacy hp)

/-- A proposed change lowers weighted total cost exactly when the
weighted time saving exceeds its combined other cost increases. -/
theorem time_saving_cutover (wt ws wp time space privacy save extraSpace extraPrivacy : ℝ) :
    cost wt ws wp (time - save) (space + extraSpace) (privacy + extraPrivacy) <
      cost wt ws wp time space privacy ↔
      ws * extraSpace + wp * extraPrivacy < wt * save := by
  unfold cost
  constructor <;> intro h <;> nlinarith

end QatlibQuantumCircuits.QdcNetwork22
