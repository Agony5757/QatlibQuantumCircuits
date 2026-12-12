module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Opposite signs for control and target embeddings

Fürrutter, Muñoz-Gil and Briegel, arXiv:2311.02041v2, Appendix A,
Eqs. (A1)–(A2). The dot product is the numerator of cosine similarity.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DiffusionTok23

variable {I : Type*} [Fintype I]

/-- Negating the gate embedding negates the dot-product score of a generated vector,
while leaving its absolute score unchanged. -/
theorem opposite_scores (token generated : I → ℝ) :
    ((-token) ⬝ᵥ generated) = -(token ⬝ᵥ generated) ∧
      |(-token) ⬝ᵥ generated| = |token ⬝ᵥ generated| := by
  simp [dotProduct, Finset.sum_neg_distrib]

end QatlibQuantumCircuits.DiffusionTok23
