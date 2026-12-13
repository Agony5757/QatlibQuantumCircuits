module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! # Radial first-order phase correction

Gu and collaborators, arXiv:2208.04100v2, Theorem 1 and Eq. (S4).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace QatlibQuantumCircuits.HermPhase22

/-- Real diagonal expectations of the two Kraus actions make the
coefficient in the first-order perturbation real. -/
theorem coefficient_real {K : Type*} [Fintype K] (a b : K → ℂ)
    (ha : ∀ k, conj (a k) = a k) (hb : ∀ k, conj (b k) = b k) :
    conj ((∑ k, a k * conj (b k)) - 1) = (∑ k, a k * conj (b k)) - 1 := by
  simp only [map_sub, map_sum, map_mul, ha, hb, map_one]

/-- A real radial correction with strictly positive remaining amplitude
preserves the argument of the original eigenvalue. -/
theorem positive_radial_correction (eigenvalue coefficient : ℂ)
    (hReal : conj coefficient = coefficient) (hAmplitude : 0 < 1 + coefficient.re) :
    Complex.arg (eigenvalue + eigenvalue * coefficient) = Complex.arg eigenvalue := by
  have hCoeff : (coefficient.re : ℂ) = coefficient := by
    apply Complex.ext
    · simp
    · simpa using (Complex.conj_eq_iff_im.1 hReal).symm
  have hFactor : eigenvalue + eigenvalue * coefficient = eigenvalue * ((1 + coefficient.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, hCoeff]
    ring
  rw [hFactor, Complex.arg_mul_real hAmplitude]

end QatlibQuantumCircuits.HermPhase22
