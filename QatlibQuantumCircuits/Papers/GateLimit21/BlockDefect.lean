module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Vanishing defect for scalar multiples of one unitary block

Rakyta and Zimborás, arXiv:2109.06770v4, §2.2, Eqs. (3)–(4).
Each cost term subtracts the upper-left entry of a cross-block product
times the identity.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GateLimit21

open Matrix

/-- Cross products between scalar multiples of a common unitary are scalar
identities, so the individual terms of the source defect vanish. -/
theorem scalar_blocks_zero_defect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (unitary : Matrix ι ι ℂ) (rightInverse : unitary * unitaryᴴ = 1)
    (a b : ℂ) (first : ι) :
    let cross := (a • unitary) * (b • unitary)ᴴ
    cross - cross first first • (1 : Matrix ι ι ℂ) = 0 := by
  have scalarCross : (a • unitary) * (b • unitary)ᴴ =
      (a * star b) • (1 : Matrix ι ι ℂ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, rightInverse, mul_comm (star b) a]
  dsimp only
  rw [scalarCross]
  simp

end QatlibQuantumCircuits.GateLimit21
