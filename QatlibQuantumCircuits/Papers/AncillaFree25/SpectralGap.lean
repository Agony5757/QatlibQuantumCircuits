module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! # Eigenvalue chord and trace complement for a two-level unitary

Morisaki, Sano and Akibue, arXiv:2510.05816v1, §2.1,
Proposition 2.1, equations (2.8)–(2.11).
-/

@[expose] public section

namespace QatlibQuantumCircuits.AncillaFree25

/-- For two unit-modulus eigenvalues, the quarter squared chord length
is one minus the quarter squared modulus of their sum. -/
theorem chord_trace_complement (e₁ e₂ : ℂ)
    (h₁ : Complex.normSq e₁ = 1) (h₂ : Complex.normSq e₂ = 1) :
    Complex.normSq (e₁ - e₂) / 4 = 1 - Complex.normSq (e₁ + e₂) / 4 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im] at h₁ h₂ ⊢
  linear_combination h₁ / 2 + h₂ / 2

end QatlibQuantumCircuits.AncillaFree25
