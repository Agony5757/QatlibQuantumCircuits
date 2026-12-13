module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Conditional Pauli eigenvalues with a shared angle

Brillant and collaborators, arXiv:2603.12054v2, §II B, Eqs. (9) and (15).
-/

@[expose] public section

namespace QatlibQuantumCircuits.PauliCorr26

/-- The twirled eigenvalue of a Pauli component is its probability-weighted sign. -/
noncomputable def pauliFactor (anticommutes : Bool) (θ : ℝ) : ℝ :=
  Real.cos θ ^ 2 + (if anticommutes then -1 else 1) * Real.sin θ ^ 2

/-- Commuting and anticommuting components have exactly the eigenvalues
used in the product formula. -/
theorem factor_eq (anticommutes : Bool) (θ : ℝ) :
    pauliFactor anticommutes θ = if anticommutes then Real.cos (2 * θ) else 1 := by
  cases anticommutes
  · simp [pauliFactor]
  · rw [Real.cos_two_mul]
    simp only [pauliFactor, ite_true, neg_one_mul]
    linarith [Real.sin_sq_add_cos_sq θ]

/-- With the same uniform two-point angle at both anticommuting layers, the
eigenvalue exceeds the independently averaged value by a squared contrast. -/
theorem shared_angle_gap (θ φ : ℝ) :
    (pauliFactor true θ ^ 2 + pauliFactor true φ ^ 2) / 2 -
        ((pauliFactor true θ + pauliFactor true φ) / 2) ^ 2 =
      (Real.cos (2 * θ) - Real.cos (2 * φ)) ^ 2 / 4 := by
  rw [factor_eq, factor_eq]
  simp only [ite_true]
  ring

end QatlibQuantumCircuits.PauliCorr26
