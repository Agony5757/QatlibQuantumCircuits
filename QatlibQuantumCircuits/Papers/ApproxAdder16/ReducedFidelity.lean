module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Basis-target fidelity after discarding residual registers

Lamata and collaborators, arXiv:1611.07851v2, Eq. (7) and its partial trace.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace QatlibQuantumCircuits.ApproxAdder16

/-- The reduced output matrix of a joint pure output with an unobserved
register is a sum over its residual pure branches. -/
noncomputable def reduced {R X : Type*} [Fintype R] (ψ : R → X → ℂ) : Matrix X X ℂ :=
  fun x y => ∑ r, ψ r x * conj (ψ r y)

/-- For a basis-state target, the trace fidelity is the sum of squared
amplitudes for that output across all residual labels. -/
theorem basis_fidelity {R X : Type*} [Fintype R] (ψ : R → X → ℂ) (x : X) :
    (reduced ψ x x).re = ∑ r, Complex.normSq (ψ r x) := by
  simp [reduced, Complex.mul_conj, Complex.re_sum]

/-- Unit-magnitude branch phases, including a global phase, preserve
this basis-target fidelity. -/
theorem branch_phases_preserve_fidelity {R X : Type*} [Fintype R] (ψ : R → X → ℂ)
    (phase : R → ℂ) (hPhase : ∀ r, Complex.normSq (phase r) = 1) (x : X) :
    (reduced (fun r y => phase r * ψ r y) x x).re = (reduced ψ x x).re := by
  rw [basis_fidelity, basis_fidelity]
  simp [map_mul, hPhase]

end QatlibQuantumCircuits.ApproxAdder16
