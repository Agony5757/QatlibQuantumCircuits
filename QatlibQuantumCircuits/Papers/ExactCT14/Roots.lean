module

public import QatlibQuantumCircuits.Papers.CliffordZx18.EighthRootReduction
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Complex coordinates for Russell's dyadic synthesis

Russell, arXiv:1408.6202v1, §2. The phase is the existing exponential T phase.
We keep the positive square root explicit, including the sign of the imaginary unit
under conjugation. Both signs matter for exact synthesis on amplitudes.
-/

@[expose] public section

noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Complex
open scoped ComplexConjugate

/-- The same eighth root as the phase of the T gate. -/
abbrev ζ : ℂ := CliffordZx18.omega

/-- The real, positive square root of two embedded in the scalars. -/
def rTwo : ℂ := (Real.sqrt 2 : ℝ)

/-- The uniformizer used to measure denominators. -/
def δ : ℂ := 1 + ζ

/-- A denominator-free complex expression for the phase. -/
theorem phase_formula : ζ = rTwo / 2 + rTwo / 2 * I := by
  unfold ζ CliffordZx18.omega rTwo
  rw [Complex.exp_mul_I]
  have h : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]
  push_cast
  rfl

/-- Squaring the positive normalization. -/
theorem rTwo_sq : rTwo ^ 2 = 2 := by
  unfold rTwo
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Division by the normalization is legitimate. -/
theorem rTwo_ne : rTwo ≠ 0 := by
  intro h
  have e := rTwo_sq
  rw [h] at e
  norm_num at e

/-- Two T phases are the phase of the S gate. -/
theorem phase_sq : ζ ^ 2 = I := by
  unfold ζ CliffordZx18.omega
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- The fourth power relation used by the polynomial normal form. -/
theorem phase_four : ζ ^ 4 = -1 := CliffordZx18.omega_pow_four

/-- T has period eight. -/
theorem phase_eight : ζ ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, phase_four]
  norm_num

/-- The square root also belongs to the integral phase span. -/
theorem rTwo_as_phase : rTwo = ζ - ζ ^ 3 := by
  rw [show 3 = 2 + 1 from rfl, pow_succ, phase_sq, phase_formula]
  linear_combination (rTwo / 2) * Complex.I_sq

/-- Complex conjugation fixes the real normalization. -/
@[simp] theorem conj_rTwo : conj rTwo = rTwo := Complex.conj_ofReal _

/-- The inverse phase in the same basis. -/
theorem conj_phase : conj ζ = -ζ ^ 3 := by
  rw [show 3 = 2 + 1 from rfl, pow_succ, phase_sq, phase_formula]
  simp only [map_add, map_mul, map_div₀, conj_rTwo, map_ofNat, Complex.conj_I]
  linear_combination (rTwo / 2) * Complex.I_sq

/-- Each phase has unit modulus. -/
theorem phase_norm : conj ζ * ζ = 1 := by
  rw [conj_phase, neg_mul, ← pow_succ, phase_four, neg_neg]

/-- δ has positive squared modulus. -/
theorem delta_norm : conj δ * δ = 2 + rTwo := by
  unfold δ
  rw [map_add, map_one, add_mul, mul_add (conj ζ), phase_norm, rTwo_as_phase, conj_phase]
  ring

/-- A nonzero denominator for every exponent. -/
theorem delta_ne : δ ≠ 0 := by
  intro h
  have he : ζ = -1 := by unfold δ at h; linear_combination h
  have hf := phase_four
  rw [he] at hf
  norm_num at hf

/-- The rational and irrational coordinates of an integral quadratic number are unique. -/
theorem quadratic_eq {a b c d : ℤ} (h : (a : ℂ) + b * rTwo = c + d * rTwo) :
    a = c ∧ b = d := by
  have hr : (a : ℝ) + b * Real.sqrt 2 = c + d * Real.sqrt 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  have hb : b = d := by
    by_contra hne
    apply (irrational_sqrt_two.intCast_mul (sub_ne_zero.mpr hne)).ne_int (c - a)
    push_cast
    linear_combination hr
  subst d
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

end QatlibQuantumCircuits.ExactCT14
