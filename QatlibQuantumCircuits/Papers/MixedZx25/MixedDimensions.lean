module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Fin

/-! # Composing mixed-dimension unary spiders

Poór, Shaikh and Wang, arXiv:2405.10896v2, §2.2 and rule (S1).
The label survives only where all incident dimensions admit it.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MixedZx25

open Matrix

/-- The one-input one-output spider between unequal dimensions. -/
def unary {R : Type*} [Zero R] (inputs outputs : ℕ)
    (weight : ℕ → R) : Matrix (Fin outputs) (Fin inputs) R :=
  Matrix.of fun i j => if i.val = j.val then weight i.val else 0

/-- The middle wire imposes its dimension cutoff and otherwise the two
phase lists multiply pointwise. -/
theorem mixed_unary_fusion {R : Type*} [Semiring R] (inputs middle outputs : ℕ)
    (first second : ℕ → R) :
    unary middle outputs second * unary inputs middle first =
      unary inputs outputs (fun k => if k < middle then second k * first k else 0) := by
  ext row col
  rw [Matrix.mul_apply]
  by_cases allowed : row.val < middle
  · rw [Fintype.sum_eq_single (⟨row.val, allowed⟩ : Fin middle)]
    · simp [unary, allowed]
    · intro k different
      have unequal : row.val ≠ k.val := fun same => different (Fin.ext same.symm)
      simp [unary, unequal]
  · have allZero : ∀ k : Fin middle, row.val ≠ k.val := fun k same => allowed (same ▸ k.isLt)
    simp [unary, allowed, allZero]

end QatlibQuantumCircuits.MixedZx25
