module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

/-! # Polarization phases in the routing model

arXiv:2609.11333v1, Eqs. (11)–(13).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RydbergRoute26

/-- Two phase factors with opposite linear phase and a common nonlinear phase. -/
noncomputable def amplitudeFactors (linear nonlinear : ℝ) : ℂ × ℂ :=
  (Complex.exp ((-(linear + nonlinear) : ℝ) * Complex.I),
    Complex.exp (((linear - nonlinear) : ℝ) * Complex.I))

/-- The half-pi tuning gives the two opposite polarization signs in Eq. (12). -/
theorem tuned_factors :
    amplitudeFactors (Real.pi / 2) (Real.pi / 2) = (-1, 1) := by
  unfold amplitudeFactors
  rw [show -(Real.pi / 2 + Real.pi / 2) = -Real.pi by ring, sub_self,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- The opposite linear tuning gives the polarization signs in Eq. (13). -/
theorem opposite_tuned_factors :
    amplitudeFactors (-Real.pi / 2) (Real.pi / 2) = (1, -1) := by
  unfold amplitudeFactors
  rw [show -(-Real.pi / 2 + Real.pi / 2) = 0 by ring,
    show -Real.pi / 2 - Real.pi / 2 = -Real.pi by ring,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- Applying the two tabulated sign patterns in sequence gives a common
minus phase to both polarization modes. -/
theorem paired_routing_phase :
    (amplitudeFactors (Real.pi / 2) (Real.pi / 2)).1 *
        (amplitudeFactors (-Real.pi / 2) (Real.pi / 2)).1 = -1 ∧
      (amplitudeFactors (Real.pi / 2) (Real.pi / 2)).2 *
        (amplitudeFactors (-Real.pi / 2) (Real.pi / 2)).2 = -1 := by
  simp [tuned_factors, opposite_tuned_factors]

end QatlibQuantumCircuits.RydbergRoute26
