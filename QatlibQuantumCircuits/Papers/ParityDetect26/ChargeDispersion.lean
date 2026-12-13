module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

/-! # Opposite-parity transmon charge dispersion

Jiang and collaborators, arXiv:2604.02809v1, Eq. (1) and Fig. 1(c).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParityDetect26

/-- The charge-dependent cosine in the paper's model. -/
noncomputable def chargeTerm (charge parity : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (charge - (parity - 1) / 4))

/-- The two physical parity labels shift the cosine by exactly pi. -/
theorem opposite_charge_dispersion (charge : ℝ) :
    chargeTerm charge (-1) = -chargeTerm charge 1 := by
  have left : 2 * Real.pi * (charge - (-1 - 1) / 4) = 2 * Real.pi * charge + Real.pi := by ring
  have right : 2 * Real.pi * (charge - (1 - 1) / 4) = 2 * Real.pi * charge := by ring
  rw [chargeTerm, chargeTerm, left, right, Real.cos_add_pi]

/-- At the central charge degeneracy, both parity-dependent contributions vanish. -/
theorem central_charge_degeneracy :
    chargeTerm (1 / 4) 1 = 0 ∧ chargeTerm (1 / 4) (-1) = 0 := by
  have first : chargeTerm (1 / 4) 1 = 0 := by
    unfold chargeTerm
    have angle : 2 * Real.pi * (1 / 4 - (1 - 1) / 4) = Real.pi / 2 := by ring
    rw [angle, Real.cos_pi_div_two]
  exact ⟨first, by rw [opposite_charge_dispersion, first, neg_zero]⟩

end QatlibQuantumCircuits.ParityDetect26
