module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Sequential lambda boxes

Ng and Wang, arXiv:1706.09877v1, §2, rules (L3)–(L5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.UniversalZx17

/-- The diagonal map of a lambda-labelled box, extended to a complex label for phase maps. -/
def lambdaBox (label : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then label else 1

/-- A box labelled one has identity semantics, as in (L3). -/
theorem lambda_one : lambdaBox 1 = 1 := by simp [lambdaBox]

/-- Sequential lambda boxes multiply their labels, as in (L4). -/
theorem lambda_mul (a b : ℂ) : lambdaBox a * lambdaBox b = lambdaBox (a * b) := by
  simp only [lambdaBox, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  cases v <;> simp

/-- The scalar box commutes with every one-input, one-output Z-phase, as in (L5). -/
theorem lambda_commutes_with_phase (a z : ℂ) : lambdaBox a * lambdaBox z = lambdaBox z * lambdaBox a := by
  rw [lambda_mul, lambda_mul, mul_comm]

end QatlibQuantumCircuits.UniversalZx17
