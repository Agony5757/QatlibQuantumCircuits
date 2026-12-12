module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Diagonal phase vectors and the basis-vector obstruction

Lombardi, Ma and Wright, arXiv:2310.08870v1, §2.3 and Example 2.4.
These algebraic identities concern the finite-dimensional unitary synthesis model.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OneQuery23

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two diagonal multipliers commute on every basis-indexed vector. -/
theorem diagonal_commute (a b x : I → ℂ) :
    Matrix.diagonal a *ᵥ (Matrix.diagonal b *ᵥ x) =
      Matrix.diagonal b *ᵥ (Matrix.diagonal a *ᵥ x) := by
  funext i
  simp [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm (a i) (b i)]

/-- Mapping a nonzero uniform vector to a basis vector by a diagonal multiplier
forces the selected diagonal entry to be the reciprocal of the uniform amplitude. -/
theorem forced_diagonal (a : I → ℂ) (i : I) {c : ℂ} (hc : c ≠ 0)
    (maps : Matrix.diagonal a *ᵥ (fun _ => c) = Pi.single i 1) :
    a i = c⁻¹ := by
  have h := congrFun maps i
  simp only [Matrix.mulVec_diagonal, Pi.single_eq_same] at h
  calc
    a i = (a i * c) * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
    _ = c⁻¹ := by rw [h, one_mul]

end QatlibQuantumCircuits.OneQuery23
