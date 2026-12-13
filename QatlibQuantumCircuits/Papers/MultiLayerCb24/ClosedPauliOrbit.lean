module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic

/-! # A two-layer Pauli orbit and its repeated coefficient

Calzona and collaborators, arXiv:2412.09332v2, Eqs. (11)–(14) and Fig. 3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MultiLayerCb24

/-- If the first layer goes to the intermediate Pauli and the second returns
to the original Pauli, the closed orbit has the product eigenvalue. -/
theorem closed_two_layer_coefficient {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (blue green : V →ₗ[ℝ] V) (first middle : V) (fb fg : ℝ)
    (blueStep : blue first = fb • middle) (greenStep : green middle = fg • first) :
    (green.comp blue) first = (fb * fg) • first := by
  simp [LinearMap.comp_apply, blueStep, greenStep, smul_smul]

/-- Repeating the closed two-layer orbit raises that product to the number
of layer pairs. -/
theorem repeated_closed_orbit {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (blue green : V →ₗ[ℝ] V) (first middle : V) (fb fg : ℝ)
    (blueStep : blue first = fb • middle) (greenStep : green middle = fg • first) (n : ℕ) :
    (green.comp blue)^[n] first = (fb * fg) ^ n • first := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul,
      closed_two_layer_coefficient blue green first middle fb fg blueStep greenStep,
      smul_smul, pow_succ]

end QatlibQuantumCircuits.MultiLayerCb24
