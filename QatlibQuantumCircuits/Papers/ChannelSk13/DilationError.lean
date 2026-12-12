module

public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.Abel

/-! # Dilation conjugation error

Wang, Berry, de Oliveira and Sanders, arXiv:1305.2783v2, Proposition 2.
This is the conjugation estimate in a submultiplicative norm with isometric
adjoint. The reduced-channel trace norm requires a separate bridge.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ChannelSk13

/-- If both dilations and the input have norm at most one, conjugation by
the two dilations differs by at most twice the dilation error. -/
theorem conjugation_error_le {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A]
    (u v state : A) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hstate : ‖state‖ ≤ 1) :
    ‖u * state * star u - v * state * star v‖ ≤ 2 * ‖u - v‖ := by
  have expand : u * state * star u - v * state * star v =
      ((u - v) * state) * star u + (v * state) * star (u - v) := by
    rw [star_sub, sub_mul, sub_mul, mul_sub]
    abel
  have left : ‖((u - v) * state) * star u‖ ≤ ‖u - v‖ := by
    calc
      _ ≤ ‖(u - v) * state‖ * ‖star u‖ := norm_mul_le _ _
      _ ≤ (‖u - v‖ * ‖state‖) * 1 := by
        rw [norm_star]
        exact mul_le_mul (norm_mul_le _ _) hu (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖u - v‖ := by simpa using mul_le_mul_of_nonneg_left hstate (norm_nonneg (u-v))
  have right : ‖(v * state) * star (u - v)‖ ≤ ‖u - v‖ := by
    calc
      _ ≤ ‖v * state‖ * ‖star (u - v)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖u - v‖ := by
        rw [norm_star]
        have withinBudget : ‖v * state‖ ≤ 1 := (norm_mul_le _ _).trans (by
          simpa using mul_le_mul hv hstate (norm_nonneg _) zero_le_one)
        exact mul_le_mul_of_nonneg_right withinBudget (norm_nonneg _)
      _ = ‖u - v‖ := one_mul _
  rw [expand, two_mul]
  exact (norm_add_le _ _).trans (add_le_add left right)

end QatlibQuantumCircuits.ChannelSk13
