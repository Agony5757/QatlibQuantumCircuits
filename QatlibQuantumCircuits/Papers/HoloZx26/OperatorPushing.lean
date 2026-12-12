module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Operator pushing through a code isometry

Wan et al., arXiv:2601.04467v3, Eqs. (16)–(18).
Boundary stabilizers fix the encoding map and logical actions
intertwine with their boundary representatives.
-/

@[expose] public section

namespace QatlibQuantumCircuits.HoloZx26

open Matrix

/-- A boundary stabilizer compresses to identity on the logical basis. -/
theorem compress_stabilizer {Logical Boundary : Type*}
    [Fintype Logical] [Fintype Boundary] [DecidableEq Logical]
    (encode : Matrix Boundary Logical ℂ) (boundary : Matrix Boundary Boundary ℂ)
    (isometry : encodeᴴ * encode = 1) (stabilizes : boundary * encode = encode) :
    encodeᴴ * boundary * encode = 1 := by
  rw [Matrix.mul_assoc, stabilizes, isometry]

/-- Composing two boundary operators that realize logical actions
pushes their product to the logical side in the same order. -/
theorem push_mul {Logical Boundary : Type*} [Fintype Logical] [Fintype Boundary]
    (encode : Matrix Boundary Logical ℂ)
    (first second : Matrix Boundary Boundary ℂ) (x y : Matrix Logical Logical ℂ)
    (h₁ : first * encode = encode * x) (h₂ : second * encode = encode * y) :
    first * second * encode = encode * (x * y) := by
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc]

end QatlibQuantumCircuits.HoloZx26
