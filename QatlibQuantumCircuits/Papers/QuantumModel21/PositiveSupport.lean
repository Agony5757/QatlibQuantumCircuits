module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Kernel of a finite sum of positive matrices

Ying, arXiv:2104.11359v1, §4.1, Theorem 1, Eq. (9). This is the kernel
identity dual to the equality of support subspaces.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QuantumModel21

open scoped Matrix ComplexOrder

/-- A vector lies in the kernel of a finite positive sum exactly when it lies in every
summand's kernel. The empty sum includes all vectors. -/
theorem positive_sum_kernel {I V : Type*} [Fintype V]
    (s : Finset I) (A : I → Matrix V V ℂ) (x : V → ℂ)
    (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i) *ᵥ x = 0 ↔ ∀ i ∈ s, A i *ᵥ x = 0 := by
  rw [← (Matrix.posSemidef_sum s hA).dotProduct_mulVec_zero_iff (x := x), Matrix.sum_mulVec,
    dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i hi => (hA i hi).dotProduct_mulVec_nonneg x)]
  exact forall_congr' fun i => forall_congr' fun hi => (hA i hi).dotProduct_mulVec_zero_iff

end QatlibQuantumCircuits.QuantumModel21
