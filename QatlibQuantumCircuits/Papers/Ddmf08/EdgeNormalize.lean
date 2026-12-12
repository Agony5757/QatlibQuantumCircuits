module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Normalizing a matrix decision node

Yamashita, Minato and Miller, arXiv:0809.2336v1, Definitions 6–8
and Fig. 6. The stated matrix multiplication order illuminates the order
of the outgoing correction required for general invertible matrices.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Ddmf08

open Matrix

/-- Evaluation through one binary decision node, in incoming-edge order. -/
def evaluateNode {G : Type*} [Group G]
    (incoming low high lowTail highTail : G) (bit : Bool) : G :=
  if bit then incoming * high * highTail else incoming * low * lowTail

/-- Moving the zero-edge weight to the incoming edge preserves both
evaluations when the corresponding inverse acts on the left of the
one-edge weight. -/
theorem normalize_node {G : Type*} [Group G]
    (incoming low high lowTail highTail : G) (bit : Bool) :
    evaluateNode (incoming * low) 1 (low⁻¹ * high) lowTail highTail bit =
      evaluateNode incoming low high lowTail highTail bit := by
  cases bit <;> simp [evaluateNode, mul_assoc]

/-- The right-inverse update shown in Fig. 6 preserves the one branch
exactly when the two outgoing edge weights commute. -/
theorem right_inverse_update_iff {G : Type*} [Group G]
    (incoming low high lowTail highTail : G) :
    evaluateNode (incoming * low) 1 (high * low⁻¹) lowTail highTail true =
      evaluateNode incoming low high lowTail highTail true ↔ low * high = high * low := by
  change incoming * low * (high * low⁻¹) * highTail = incoming * high * highTail ↔ _
  rw [mul_left_inj, mul_assoc incoming, mul_right_inj, ← mul_assoc low, mul_inv_eq_iff_eq_mul]

/-- The phase gate S and bit flip X give a failure even for two-by-two
unitary weights. The printed update changes the branch beyond a global scalar. -/
theorem right_inverse_update_fails :
    ∃ low high : Matrix Bool Bool ℂ,
      low * lowᴴ = 1 ∧ high * highᴴ = 1 ∧
        ∀ phase : ℂ, low * (high * lowᴴ) ≠ phase • high := by
  let low := Matrix.diagonal (fun bit : Bool => if bit then Complex.I else 1)
  let high : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = !b then 1 else 0
  refine ⟨low, high, ?_, ?_, ?_⟩
  · ext a b
    cases a <;> cases b <;> simp [low, Matrix.mul_apply, Matrix.diagonal]
  · ext a b
    cases a <;> cases b <;> simp [high, Matrix.mul_apply]
  · intro phase eq
    have topRight := congrArg (fun m : Matrix Bool Bool ℂ => m false true) eq
    have bottomLeft := congrArg (fun m : Matrix Bool Bool ℂ => m true false) eq
    have h₁ : -Complex.I = phase := by
      change (low * (high * lowᴴ)) false true = (phase • high) false true at topRight
      simpa [Matrix.mul_apply, low, high, Matrix.diagonal, Matrix.smul_apply] using topRight
    have h₂ : Complex.I = phase := by
      change (low * (high * lowᴴ)) true false = (phase • high) true false at bottomLeft
      simpa [Matrix.mul_apply, low, high, Matrix.diagonal, Matrix.smul_apply] using bottomLeft
    have impossible := congrArg Complex.im (h₂.trans h₁.symm)
    norm_num at impossible

end QatlibQuantumCircuits.Ddmf08
