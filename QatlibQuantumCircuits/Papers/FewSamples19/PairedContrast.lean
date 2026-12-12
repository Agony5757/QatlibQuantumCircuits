module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-! # The paired-state contrast used in randomized benchmarking

Helsen, Wallman, Flammia and Wehner, arXiv:1701.04299v3, §II and Eq. (6).
-/

@[expose] public section

namespace QatlibQuantumCircuits.FewSamples19

/-- The half-difference of the two state preparations. -/
noncomputable def contrast {V : Type*} (ρ σ : Matrix V V ℂ) : Matrix V V ℂ :=
  (1 / 2 : ℂ) • (ρ - σ)

/-- Equal traces make the paired input contrast traceless. -/
theorem contrast_traceless {V : Type*} [Fintype V] (ρ σ : Matrix V V ℂ)
    (h : ρ.trace = σ.trace) : (contrast ρ σ).trace = 0 := by
  simp [contrast, Matrix.trace_sub, h]

/-- Differencing the two recorded expectations cancels their common offset. -/
theorem paired_expectation_cancels_offset {V : Type*} (measure : Matrix V V ℂ →ₗ[ℂ] ℂ)
    (ρ σ : Matrix V V ℂ) (offset : ℂ) :
    ((measure ρ + offset) - (measure σ + offset)) / 2 = measure (contrast ρ σ) := by
  simp [contrast, map_sub, smul_eq_mul]
  ring

end QatlibQuantumCircuits.FewSamples19
