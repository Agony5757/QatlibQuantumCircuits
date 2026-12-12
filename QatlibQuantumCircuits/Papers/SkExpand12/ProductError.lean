module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Abel

/-! # The split-and-recombine error bound

Trung, Van Meter and Horsman, arXiv:1209.4139v1, §3, Eqs. (12)–(15).
The distance is the Frobenius norm of the difference.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SkExpand12

open Matrix
open scoped Matrix.Norms.Frobenius

private theorem frobeniusSq_eq_trace_re {n : ℕ} (m : Matrix (Fin n) (Fin n) ℂ) :
    ‖m‖ ^ 2 = (trace (mᴴ * m)).re := by
  have entry (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have nonnegative : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖m i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt nonnegative, trace, diag, mul_apply, Complex.re_sum, conjTranspose_apply, entry]
  exact Finset.sum_comm

private theorem frobenius_unitary_left {n : ℕ} (u x : Matrix (Fin n) (Fin n) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖u * x‖ = ‖x‖ := by
  have hunit : uᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [frobeniusSq_eq_trace_re, conjTranspose_mul, mul_assoc]
  rw [← mul_assoc uᴴ u x, hunit, one_mul]

private theorem frobenius_unitary_right {n : ℕ} (x u : Matrix (Fin n) (Fin n) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖x * u‖ = ‖x‖ := by
  have hunit : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [frobeniusSq_eq_trace_re, conjTranspose_mul]
  calc
    _ = (trace (uᴴ * (xᴴ * x) * u)).re := by simp only [mul_assoc]
    _ = (trace (u * (uᴴ * (xᴴ * x)))).re := by rw [trace_mul_comm]
    _ = _ := by rw [← mul_assoc, hunit, one_mul]

/-- The error of recombining two approximations is at most the sum of their
separate Frobenius errors. Only the outer factors used for norm invariance
need to be unitary. -/
theorem product_error_le {n : ℕ} (u₁ u₂ v₁ v₂ : Matrix (Fin n) (Fin n) ℂ)
    (hu₂ : u₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hv₁ : v₁ ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ‖u₁ * u₂ - v₁ * v₂‖ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
  have split : u₁ * u₂ - v₁ * v₂ = (u₁ - v₁) * u₂ + v₁ * (u₂ - v₂) := by
    rw [sub_mul, mul_sub]
    abel
  calc
    ‖u₁ * u₂ - v₁ * v₂‖ ≤ ‖(u₁ - v₁) * u₂‖ + ‖v₁ * (u₂ - v₂)‖ := by
      rw [split]
      exact norm_add_le _ _
    _ = ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
      rw [frobenius_unitary_right _ _ hu₂, frobenius_unitary_left _ _ hv₁]

/-- Two local error budgets yield their sum after the SSE recombination. -/
theorem product_error_budget {n : ℕ} (u₁ u₂ v₁ v₂ : Matrix (Fin n) (Fin n) ℂ)
    (hu₂ : u₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hv₁ : v₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {ε₁ ε₂ : ℝ} (h₁ : ‖u₁ - v₁‖ ≤ ε₁) (h₂ : ‖u₂ - v₂‖ ≤ ε₂) :
    ‖u₁ * u₂ - v₁ * v₂‖ ≤ ε₁ + ε₂ :=
  (product_error_le u₁ u₂ v₁ v₂ hu₂ hv₁).trans (add_le_add h₁ h₂)

end QatlibQuantumCircuits.SkExpand12
