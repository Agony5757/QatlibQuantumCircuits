module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.NormNum

/-! # Single-excitation transfer in two acoustic modes

arXiv:1906.11340v2, cQAD coupling discussion and Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AcousticQram19

/-- Amplitudes from one occupied mode under a real exchange interaction. -/
noncomputable def oneExcitation (angle : ℝ) : ℂ × ℂ :=
  ((Real.cos angle : ℂ), -Complex.I * (Real.sin angle : ℂ))

/-- At the swap angle the excitation moves entirely to the other mode,
with the phase dictated by the exchange Hamiltonian. -/
theorem swap_angle :
    oneExcitation (Real.pi / 2) = (0, -Complex.I) := by
  simp [oneExcitation, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- At half the swap angle both mode probabilities are exactly one half. -/
theorem balanced_angle :
    Complex.normSq (oneExcitation (Real.pi / 4)).1 = 1 / 2 ∧
      Complex.normSq (oneExcitation (Real.pi / 4)).2 = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [oneExcitation, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.normSq_mul,
    Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
  constructor <;> nlinarith

end QatlibQuantumCircuits.AcousticQram19
