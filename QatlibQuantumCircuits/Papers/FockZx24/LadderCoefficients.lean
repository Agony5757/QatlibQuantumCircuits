module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring

/-! # Fock-basis coefficients of creation and annihilation

Shaikh, Yeh and Gogioso, arXiv:2406.02905v1, §3.1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FockZx24

/-- Creation shifts coefficients up and inserts a zero at the vacuum coefficient. -/
noncomputable def create (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.sqrt (n + 1) * f n

/-- Annihilation shifts coefficients down by one with the ladder weight. -/
noncomputable def annihilate (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n + 1) * f (n + 1)

/-- The coefficient-domain commutator is the identity, including at the vacuum. -/
theorem ladder_commutator (f : ℕ → ℝ) (n : ℕ) :
    annihilate (create f) n - create (annihilate f) n = f n := by
  cases n with
  | zero => simp [create, annihilate]
  | succ n =>
    simp only [annihilate, create, Nat.cast_succ]
    rw [← mul_assoc, ← mul_assoc, ← sq, ← sq,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1 + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]
    ring

end QatlibQuantumCircuits.FockZx24
