module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Proportional equality of block semantics

Lehmann, Caldwell and Rand, arXiv:2205.05781v2, §§3.2–3.3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.VyZx22

open scoped Kronecker

/-- The block matrices agree after multiplying the second by a nonzero scalar. -/
def Proportional {X Y : Type*} (A B : Matrix Y X ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ A = c • B

/-- Proportional matrix semantics is an equivalence relation. -/
theorem proportional_equivalence {X Y : Type*} : Equivalence (@Proportional X Y) := by
  refine ⟨fun A => ⟨1, one_ne_zero, by simp⟩, ?_, ?_⟩
  · rintro A B ⟨c, hn, rfl⟩
    exact ⟨c⁻¹, inv_ne_zero hn, by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]⟩
  · rintro A B C ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, by rw [smul_smul]⟩

/-- Vertical composition of blocks respects proportionality. -/
theorem proportional_compose {X Y Z : Type*} [Fintype Y]
    {A A' : Matrix Y X ℂ} {B B' : Matrix Z Y ℂ}
    (hA : Proportional A A') (hB : Proportional B B') :
    Proportional (B * A) (B' * A') := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  exact ⟨b * a, mul_ne_zero hb ha, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

/-- Tensor stacking of blocks respects proportionality. -/
theorem proportional_stack {X Y U V : Type*}
    {A A' : Matrix Y X ℂ} {B B' : Matrix V U ℂ}
    (hA : Proportional A A') (hB : Proportional B B') :
    Proportional (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  exact ⟨a * b, mul_ne_zero ha hb, by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]⟩

end QatlibQuantumCircuits.VyZx22
