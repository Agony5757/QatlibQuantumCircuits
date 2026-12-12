module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # The SWAP corner and the controlled-U gate-count threshold

Zhang, Vala, Sastry and Whaley, arXiv:quant-ph/0308167v1,
Theorems 1–2 and the SWAP corner of Figure 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ControlledU03

/-- At the SWAP coordinates, either of the two chamber bounds in Theorem 1
imposes the same lower bound on the number of applications. -/
theorem swap_budget {γ : ℝ} (positive : 0 < γ) (n : ℕ)
    (chamber : Real.pi / 2 + Real.pi / 2 + Real.pi / 2 ≤ n * γ ∨
      Real.pi / 2 - Real.pi / 2 - Real.pi / 2 ≥ Real.pi - n * γ) :
    ⌈(3 * Real.pi / 2) / γ⌉₊ ≤ n := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ positive).mpr
  rcases chamber with region | region <;> linarith

/-- The real threshold and the natural ceiling formulation agree for every
positive controlled-U angle. -/
theorem threshold_iff {γ : ℝ} (positive : 0 < γ) (n : ℕ) :
    ⌈(3 * Real.pi / 2) / γ⌉₊ ≤ n ↔ 3 * Real.pi / 2 ≤ n * γ := by
  rw [Nat.ceil_le, div_le_iff₀ positive]

end QatlibQuantumCircuits.ControlledU03
