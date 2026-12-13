module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.FinCases

/-! # The order of the qutrit diagonal T generator

Amaro-Alcalá, Sanders and de Guise, arXiv:2407.10396v2, Eqs. (3.1) and (4.8).
-/

@[expose] public section

namespace QatlibQuantumCircuits.UnivQudit24

open scoped Matrix

/-- The qutrit primitive diagonal gate in the basis used in the paper. -/
def qutritT (ω : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![ω, 1, 1]

/-- With a primitive ninth root for its phase, the qutrit gate has identity
power exactly at the multiples of nine. -/
theorem qutrit_t_power_iff {ω : ℂ} (primitive : IsPrimitiveRoot ω 9) (n : ℕ) :
    qutritT ω ^ n = 1 ↔ 9 ∣ n := by
  rw [qutritT, Matrix.diagonal_pow, ← primitive.pow_eq_one_iff_dvd]
  constructor
  · intro heq
    simpa using congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A 0 0) heq
  · intro heq
    ext i j
    fin_cases i <;> fin_cases j <;> simp [heq]

end QatlibQuantumCircuits.UnivQudit24
