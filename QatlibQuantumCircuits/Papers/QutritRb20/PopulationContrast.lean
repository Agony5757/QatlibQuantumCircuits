module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

/-! # The qutrit phase contrast under depolarization

Morvan and collaborators, arXiv:2008.09134v1, Eqs. (2)–(3), Figure 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QutritRb20

/-- The measured qutrit Z expectation from three population values. -/
def phaseContrast (ω a b c : ℂ) : ℂ := a + ω * b + ω ^ 2 * c

/-- A nontrivial cube root has zero uniform qutrit phase contrast. -/
theorem uniform_phase_contrast_zero {ω : ℂ} (cube : ω ^ 3 = 1) (nontrivial : ω ≠ 1)
    (a : ℂ) : phaseContrast ω a a a = 0 := by
  have product : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc
      _ = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [cube, sub_self]
  have h : 1 + ω + ω ^ 2 = 0 :=
    (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr nontrivial)
  calc
    _ = (1 + ω + ω ^ 2) * a := by unfold phaseContrast; ring
    _ = 0 := by rw [h, zero_mul]

/-- Depolarization adds a uniform population to each outcome, so it rescales
the phase contrast by exactly the retained nonuniform coefficient. -/
theorem depolarized_phase_contrast {ω : ℂ} (cube : ω ^ 3 = 1) (nontrivial : ω ≠ 1)
    (scale uniform a b c : ℂ) :
    phaseContrast ω (scale * a + uniform) (scale * b + uniform) (scale * c + uniform) =
      scale * phaseContrast ω a b c := by
  calc
    _ = scale * phaseContrast ω a b c + phaseContrast ω uniform uniform uniform := by
      unfold phaseContrast
      ring
    _ = _ := by rw [uniform_phase_contrast_zero cube nontrivial, add_zero]

end QatlibQuantumCircuits.QutritRb20
