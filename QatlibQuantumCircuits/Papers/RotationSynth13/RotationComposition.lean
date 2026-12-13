module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

/-! # Exact rotations and phases in rotation-based reversible synthesis

arXiv:1302.5382v2, Eqs. (1)–(2).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RotationSynth13

/-- Real Y rotation on both amplitudes in the source convention. -/
noncomputable def rotateY (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (θ / 2) * v.1 - Real.sin (θ / 2) * v.2,
    Real.sin (θ / 2) * v.1 + Real.cos (θ / 2) * v.2)

/-- Complex X rotation on arbitrary amplitudes in the source convention. -/
noncomputable def rotateX (θ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.cos (θ / 2) : ℂ) * v.1 - Complex.I * (Real.sin (θ / 2) : ℂ) * v.2,
    (Real.cos (θ / 2) : ℂ) * v.2 - Complex.I * (Real.sin (θ / 2) : ℂ) * v.1)

/-- Sequential Y rotations compose by adding their full physical angles. -/
theorem y_rotation_add (a b : ℝ) (v : ℝ × ℝ) :
    rotateY a (rotateY b v) = rotateY (a + b) v := by
  simp only [rotateY, Prod.mk.injEq, add_div, Real.cos_add, Real.sin_add]
  constructor <;> ring

/-- At angle pi, the X rotation flips the basis amplitudes with the
complex factor that accompanies the rotation. -/
theorem x_rotation_pi (a b : ℂ) :
    rotateX Real.pi (a, b) = (-Complex.I * b, -Complex.I * a) := by
  simp [rotateX, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_mul]

end QatlibQuantumCircuits.RotationSynth13
