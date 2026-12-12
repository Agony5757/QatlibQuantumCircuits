module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Two-level extrapolation and ideal odd folding

Kurita and collaborators, arXiv:2212.11198v3, Figure 19 and Appendix A.2, Eqs. (6)–(7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.VqeZne23

/-- The first-order extrapolator returns the constant exactly for every affine noise response. -/
theorem affine_intercept (intercept slope noise r₁ r₂ : ℝ) (h : r₂ ≠ r₁) :
    r₂ / (r₂ - r₁) * (intercept + slope * r₁ * noise) -
      r₁ / (r₂ - r₁) * (intercept + slope * r₂ * noise) = intercept := by
  have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- For an exact quadratic response, the extrapolated bias is the product of the
two noise magnifications times the quadratic coefficient, with a minus sign. -/
theorem quadratic_bias (a b c noise r₁ r₂ : ℝ) (h : r₂ ≠ r₁) :
    r₂ / (r₂ - r₁) * (a + b * (r₁ * noise) + c * (r₁ * noise) ^ 2) -
      r₁ / (r₂ - r₁) * (a + b * (r₂ * noise) + c * (r₂ * noise) ^ 2) =
        a - c * r₁ * r₂ * noise ^ 2 := by
  have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- Alternating each unitary with its inverse keeps the ideal gate at every odd fold. -/
theorem inverse_pairs_preserve_gate {G : Type*} [Group G] (g : G) (k : ℕ) :
    g * (g⁻¹ * g) ^ k = g := by
  simp

end QatlibQuantumCircuits.VqeZne23
