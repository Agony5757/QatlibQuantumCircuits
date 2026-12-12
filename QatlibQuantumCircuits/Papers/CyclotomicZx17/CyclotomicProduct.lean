module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.KummerExtension

/-! # The polynomial identity in cyclotomic supplementarity

Jeandel, Perdrix, Vilmart and Wang, arXiv:1702.01945v2,
Appendix B, proof of Proposition 5.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CyclotomicZx17

open Polynomial
open scoped BigOperators

/-- The product of scalar factors at equally spaced phases reduces
to a single factor with the phase multiplied by the number of roots. -/
theorem phase_product {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {ζ : K} (primitive : IsPrimitiveRoot ζ n) (positive : 0 < n) (phase : K) :
    (∏ k ∈ Finset.range n, (1 + phase * ζ ^ k)) = 1 - (-phase) ^ n := by
  have h := congrArg (Polynomial.eval (1 : K))
    (X_pow_sub_C_eq_prod primitive positive (rfl : (-phase) ^ n = (-phase) ^ n))
  simpa [Polynomial.eval_prod, mul_comm] using h.symm

end QatlibQuantumCircuits.CyclotomicZx17
