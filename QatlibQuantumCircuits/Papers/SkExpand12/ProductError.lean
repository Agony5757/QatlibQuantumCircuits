module

public import Mathlib.Analysis.Matrix.Normed
public import Qatlib.Concepts.WalkFind.WalkSpectrum.NormalSpectralPerturbationQuan

/-! # The split-and-recombine error bound

Trung, Van Meter and Horsman, arXiv:1209.4139v1, §3, Eqs. (12)–(15).
The distance is the Frobenius norm of the difference.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SkExpand12

open Qatlib.Concepts.WalkFind.SearchAlgorithm (frobeniusSq)
open Qatlib.Concepts.WalkFind.WalkSpectrum
open scoped Matrix.Norms.Frobenius

private theorem norm_eq_sqrt_frobeniusSq {n : ℕ} (m : Matrix (Fin n) (Fin n) ℂ) :
    ‖m‖ = Real.sqrt (frobeniusSq m) := by
  simp only [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, frobeniusSq, Real.rpow_two]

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
      simp only [norm_eq_sqrt_frobeniusSq, frobeniusSq_unitary_right n n _ _ hu₂,
        frobeniusSq_unitary_left n n _ _ hv₁]

/-- Two local error budgets yield their sum after the SSE recombination. -/
theorem product_error_budget {n : ℕ} (u₁ u₂ v₁ v₂ : Matrix (Fin n) (Fin n) ℂ)
    (hu₂ : u₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hv₁ : v₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {ε₁ ε₂ : ℝ} (h₁ : ‖u₁ - v₁‖ ≤ ε₁) (h₂ : ‖u₂ - v₂‖ ≤ ε₂) :
    ‖u₁ * u₂ - v₁ * v₂‖ ≤ ε₁ + ε₂ :=
  (product_error_le u₁ u₂ v₁ v₂ hu₂ hv₁).trans (add_le_add h₁ h₂)

end QatlibQuantumCircuits.SkExpand12
