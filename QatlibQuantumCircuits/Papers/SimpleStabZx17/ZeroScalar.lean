module

public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The zero scalar in the stabilizer ZX semantics

Backens, Perdrix and Wang, arXiv:1602.04744v2, §3.4 and Theorem 3.5.
The nullary green spider at phase π denotes the scalar zero.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SimpleStabZx17

/-- Evaluate the nullary π-spider at the unique empty boundary labels. -/
theorem nullary_pi_zero :
    Zx.green 0 0 (Complex.exp ((Real.pi : ℂ) * Complex.I)) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) = 0 := by
  simp [Zx.green, Zx.uniform, Complex.exp_pi_mul_I]

/-- A disconnected nullary π-spider annihilates any matrix semantics
under tensoring with that scalar. -/
theorem nullary_pi_absorbs {M N : Type*} (matrix : Matrix M N ℂ) :
    Zx.green 0 0 (Complex.exp ((Real.pi : ℂ) * Complex.I)) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) • matrix = 0 := by
  rw [nullary_pi_zero, zero_smul]

end QatlibQuantumCircuits.SimpleStabZx17
