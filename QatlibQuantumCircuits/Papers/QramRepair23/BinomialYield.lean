module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Independent defect model for interchangeable spare capacity

Kim and collaborators, arXiv:2312.17483v3, Eq. (2) and Experimental Setup.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.QramRepair23

/-- The independent-defect probability mass at a specified defect count. -/
noncomputable def defectMass (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Yield fraction when the abstract repair policy accepts at most this
many defects in the pool of interchangeable sites. -/
noncomputable def repairYield (n spares : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (spares + 1), defectMass n k p

/-- With no accepted defects, the model reduces to all sites succeeding. -/
theorem yield_without_spares (n : ℕ) (p : ℝ) :
    repairYield n 0 p = (1 - p) ^ n := by
  simp [repairYield, defectMass]

/-- One more accepted defect adds precisely the binomial mass at that count. -/
theorem yield_increment (n spares : ℕ) (p : ℝ) :
    repairYield n (spares + 1) p =
      repairYield n spares p + defectMass n (spares + 1) p := by
  unfold repairYield
  exact Finset.sum_range_succ ..

/-- In the probability range, increasing interchangeable repair capacity
by one cannot decrease the yield. -/
theorem yield_nondecreasing (n spares : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    repairYield n spares p ≤ repairYield n (spares + 1) p := by
  rw [yield_increment]
  have hComplement : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hMass : 0 ≤ defectMass n (spares + 1) p := by
    unfold defectMass
    positivity
  linarith

end QatlibQuantumCircuits.QramRepair23
