module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact coordinates in the two-branch model of the parity-protected memory basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.ParityMemory15

noncomputable def scale : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

private theorem twice_scale_square : (2 : ℂ) * scale ^ 2 = 1 := by
  have hsq : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [scale, pow_two, ← mul_inv, hsq, mul_inv_cancel₀ (by norm_num)]

/-- Coefficients of the two orthogonal branch labels in Eq. (2). -/
noncomputable def encode (ground excited : ℂ) : ℂ × ℂ :=
  ((ground + excited) * scale, (excited - ground) * scale)

/-- Pass from the ordered branch coordinates back to the logical coefficients. -/
noncomputable def decode (left right : ℂ) : ℂ × ℂ :=
  ((left - right) * scale, (left + right) * scale)

/-- The reverse coordinate change restores arbitrary complex logical coefficients. -/
theorem restore_logical (ground excited : ℂ) :
    decode (encode ground excited).1 (encode ground excited).2 = (ground, excited) := by
  change (((ground + excited) * scale - (excited - ground) * scale) * scale,
    ((ground + excited) * scale + (excited - ground) * scale) * scale) = (ground, excited)
  apply Prod.ext
  · change ((ground + excited) * scale - (excited - ground) * scale) * scale = ground
    calc
      _ = ground * (2 * scale ^ 2) := by ring
      _ = ground := by rw [twice_scale_square, mul_one]
  · change ((ground + excited) * scale + (excited - ground) * scale) * scale = excited
    calc
      _ = excited * (2 * scale ^ 2) := by ring
      _ = excited := by rw [twice_scale_square, mul_one]

/-- Exchanging the two computational branch labels flips the ground component's sign and
preserves the excited component. -/
theorem swap_branch_coordinates (ground excited : ℂ) :
    (encode ground excited).swap = encode (-ground) excited := by
  apply Prod.ext
  · change (excited - ground) * scale = (-ground + excited) * scale
    ring
  · change (ground + excited) * scale = (excited - -ground) * scale
    ring

end QatlibQuantumCircuits.ParityMemory15
