module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic

/-! # Equal branch decays under a finite classical memory kernel

Srivastava and collaborators, arXiv:2510.13051v2, Corollary 3 and Eq. (33).
-/

@[expose] public section

namespace QatlibQuantumCircuits.BlindRb25

open scoped BigOperators

/-- The amplitudes in the weighted memory record after a number of steps. -/
noncomputable def memory {S : Type*} [Fintype S] (rate : ℝ)
    (kernel : ℕ → S → S → ℝ) (initial : S → ℝ) : ℕ → S → ℝ
  | 0 => initial
  | t + 1 => fun next => rate * ∑ prev, memory rate kernel initial t prev * kernel t prev next

/-- If every conditional transition row sums to one and branch decays coincide,
the total survival factor is geometric irrespective of the changing kernels. -/
theorem equal_rate_memory_sum {S : Type*} [Fintype S] (rate : ℝ)
    (kernel : ℕ → S → S → ℝ) (initial : S → ℝ)
    (unitRows : ∀ t i, ∑ j, kernel t i j = 1) (depth : ℕ) :
    (∑ j, memory rate kernel initial depth j) = rate ^ depth * ∑ j, initial j := by
  induction depth with
  | zero => simp [memory]
  | succ depth ih =>
    simp only [memory, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, unitRows, mul_one, ih, pow_succ', mul_assoc]

/-- Different normalized kernels with equal initial mass and common decay
therefore produce exactly the same scalar sequence signal. -/
theorem equal_rate_kernel_independence {S : Type*} [Fintype S] (rate : ℝ)
    (kernel₁ kernel₂ : ℕ → S → S → ℝ) (initial₁ initial₂ : S → ℝ)
    (norm₁ : ∀ t i, ∑ j, kernel₁ t i j = 1) (norm₂ : ∀ t i, ∑ j, kernel₂ t i j = 1)
    (mass : ∑ i, initial₁ i = ∑ i, initial₂ i) (depth : ℕ) :
    (∑ j, memory rate kernel₁ initial₁ depth j) =
      ∑ j, memory rate kernel₂ initial₂ depth j := by
  rw [equal_rate_memory_sum rate kernel₁ initial₁ norm₁, equal_rate_memory_sum rate kernel₂ initial₂ norm₂, mass]

end QatlibQuantumCircuits.BlindRb25
