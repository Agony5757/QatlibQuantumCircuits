module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Cyclotomic supplementarity of complex phases

Jeandel, arXiv:1810.05377v1, Figure 4 and the semantic calculation in §4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RationalZx18

open scoped BigOperators

/-- The phase factors of the odd-order supplementarity rule multiply to the collapsed
factor with the corresponding powered phase. -/
theorem odd_cyclotomic_phase_product (n : ℕ) (h : Odd n) (phase : ℂ) :
    (∏ w ∈ Polynomial.nthRootsFinset n (1 : ℂ), (1 + w * phase)) = 1 + phase ^ n := by
  simpa using
    ((Complex.isPrimitiveRoot_exp n h.pos.ne').pow_add_pow_eq_prod_add_mul
      (1 : ℂ) phase h).symm

/-- For an even order the same exact product acquires the opposite sign. -/
theorem even_cyclotomic_phase_product (n : ℕ) (hn : 0 < n) (h : Even n) (phase : ℂ) :
    (∏ w ∈ Polynomial.nthRootsFinset n (1 : ℂ), (1 + w * phase)) = 1 - phase ^ n := by
  simpa [h.neg_pow] using
    ((Complex.isPrimitiveRoot_exp n hn.ne').pow_sub_pow_eq_prod_sub_mul
      (1 : ℂ) (-phase) hn).symm

end QatlibQuantumCircuits.RationalZx18
