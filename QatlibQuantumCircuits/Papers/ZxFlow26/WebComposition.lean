module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

/-! # Boundary propagation of Pauli webs under composition

Kissinger and van de Wetering, arXiv:2603.09580v2, Theorem 2.4.
The signed output/input action can be written as an intertwining
identity, and intermediate actions cancel in a composition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxFlow26

open Matrix

/-- Matrices intertwining a common intermediate action compose, and
the scalar signs multiply. -/
theorem signed_web_comp {I M O R : Type*} [CommSemiring R] [Fintype I]
    [Fintype M] [Fintype O] (first : Matrix M I R) (second : Matrix O M R)
    (input : Matrix I I R) (middle : Matrix M M R) (output : Matrix O O R) (a b : R)
    (h₁ : middle * first = a • (first * input)) (h₂ : output * second = b • (second * middle)) :
    output * (second * first) = (b * a) • ((second * first) * input) := by
  calc
    output * (second * first) = (output * second) * first := (Matrix.mul_assoc _ _ _).symm
    _ = b • (second * (middle * first)) := by rw [h₂, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (b * a) • ((second * first) * input) := by
      rw [h₁, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- The usual single-wire Pauli Y matrix. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then 0 else if a then Complex.I else -Complex.I

/-- Bending a single Y action transposes its matrix and introduces
the sign used by the source on an input or internal wire. -/
theorem transpose_y_sign : pauliYᵀ = -pauliY := by
  ext a b
  cases a <;> cases b <;> simp [pauliY]

end QatlibQuantumCircuits.ZxFlow26
