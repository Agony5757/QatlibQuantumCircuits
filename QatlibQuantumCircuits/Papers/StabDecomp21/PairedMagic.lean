module

public import Mathlib.Analysis.Complex.Trigonometric
public import QatlibQuantumCircuits.Papers.CliffordZx18.EighthRootReduction

/-! # Two-term decomposition of a pair of T magic states

Kissinger and van de Wetering, arXiv:2109.01076v1, §2.1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.StabDecomp21

open CliffordZx18

/-- The normalized one-qubit T-state amplitudes in the computational basis. -/
noncomputable def magic (bit : Bool) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if bit then omega else 1

/-- The amplitudes of the even-label vector in the decomposition. -/
def evenBranch (a b : Bool) : ℂ := if a && b then Complex.I else if !a && !b then 1 else 0

/-- The amplitudes of the odd-label vector in the decomposition. -/
def oddBranch (a b : Bool) : ℂ := if a = b then 0 else 1

private theorem omega_sq : omega ^ 2 = Complex.I := by
  unfold omega
  rw [← Complex.exp_nat_mul _ 2, Nat.cast_ofNat]
  rw [show (2 : ℂ) * ((Real.pi : ℂ) / 4 * Complex.I) =
      (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  simp [Complex.exp_mul_I]

/-- The pair of T states is exactly the two displayed parity branches with their source
normalization and phases. -/
theorem paired_magic_decomposition (a b : Bool) :
    magic a * magic b = (1 / 2 : ℂ) * evenBranch a b + (omega / 2) * oddBranch a b := by
  have scale : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal h
  simp only [magic]
  rw [mul_mul_mul_comm, ← sq, scale]
  cases a <;> cases b <;> simp [evenBranch, oddBranch, ← sq, omega_sq] <;> ring

end QatlibQuantumCircuits.StabDecomp21
