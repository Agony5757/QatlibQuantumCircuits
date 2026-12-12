module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The entrywise derivative of a circuit composition

Jeandel, Perdrix and Veshchezerova, arXiv:2202.11386v5, §4,
the matrix-composition product rule.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxDerivative24

open Matrix
open scoped Kronecker

/-- Differentiating the product of two parameterized matrix factors
gives the sum of the two one-factor derivatives at every entry. -/
theorem composition_hasDerivAt {I J K : Type*} [Fintype J]
    (first : ℝ → Matrix I J ℂ) (second : ℝ → Matrix J K ℂ)
    (first' : Matrix I J ℂ) (second' : Matrix J K ℂ) (point : ℝ)
    (h₁ : ∀ i j, HasDerivAt (fun t => first t i j) (first' i j) point)
    (h₂ : ∀ j k, HasDerivAt (fun t => second t j k) (second' j k) point)
    (i : I) (k : K) :
    HasDerivAt (fun t => (first t * second t) i k)
      ((first' * second point + first point * second') i k) point := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (h₁ i j).mul (h₂ j k)

/-- The entrywise product rule also holds for parallel composition
represented by a Kronecker product. -/
theorem tensor_hasDerivAt {I₁ I₂ J₁ J₂ : Type*}
    (first : ℝ → Matrix I₁ J₁ ℂ) (second : ℝ → Matrix I₂ J₂ ℂ)
    (first' : Matrix I₁ J₁ ℂ) (second' : Matrix I₂ J₂ ℂ) (point : ℝ)
    (h₁ : ∀ i j, HasDerivAt (fun t => first t i j) (first' i j) point)
    (h₂ : ∀ i j, HasDerivAt (fun t => second t i j) (second' i j) point)
    (i₁ : I₁) (i₂ : I₂) (j₁ : J₁) (j₂ : J₂) :
    HasDerivAt (fun t => (first t ⊗ₖ second t) (i₁, i₂) (j₁, j₂))
      ((first' ⊗ₖ second point + first point ⊗ₖ second') (i₁, i₂) (j₁, j₂)) point := by
  simpa only [Matrix.add_apply, Matrix.kronecker_apply] using (h₁ i₁ j₁).fun_mul (h₂ i₂ j₂)

end QatlibQuantumCircuits.ZxDerivative24
