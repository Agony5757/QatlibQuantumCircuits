module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Exact detuned return for the ideal neighbor-site rotation

Xia and collaborators, arXiv:1501.02041v3, Fig. 4 and the detuning discussion around Eq. (2).
-/

@[expose] public section

namespace QatlibQuantumCircuits.AtomRb15

/-- The detuning ratios marked in the idealized crosstalk calculation. -/
noncomputable def detuning (n : ℕ) : ℝ :=
  Real.sqrt (16 * (n : ℝ) ^ 2 - 1)

/-- For every positive index the effective detuned rotation frequency
is exactly four times the resonant frequency times that index. -/
theorem detuned_frequency_ratio {n : ℕ} (hn : 0 < n) :
    Real.sqrt (1 + detuning n ^ 2) = 4 * (n : ℝ) := by
  have npos : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have inside : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 2 - 1 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  rw [detuning, Real.sq_sqrt inside]
  have reassemble : 1 + (16 * (n : ℝ) ^ 2 - 1) = (4 * (n : ℝ)) ^ 2 := by ring
  rw [reassemble, Real.sqrt_sq (by positivity)]

/-- At the detuned frequency, a nominal resonant quarter turn has zero
transition sine on the unaddressed site. -/
theorem quarter_transition_zero {n : ℕ} (hn : 0 < n) :
    Real.sin ((Real.pi / 4) * Real.sqrt (1 + detuning n ^ 2)) = 0 := by
  rw [detuned_frequency_ratio hn]
  have angle : (Real.pi / 4) * (4 * (n : ℝ)) = n * Real.pi := by ring
  rw [angle, Real.sin_nat_mul_pi]

end QatlibQuantumCircuits.AtomRb15
