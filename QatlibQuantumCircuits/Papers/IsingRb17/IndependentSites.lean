module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

/-! # Factorization of the uncorrelated spin-one Ising expression

Fong and Merkel, arXiv:1703.09747v1, Eqs. (5) and (10).
-/

@[expose] public section

namespace QatlibQuantumCircuits.IsingRb17

open scoped BigOperators

/-- The three local spin-one weights for diagonal covariance. -/
noncomputable def siteWeight (damping phase : ℂ) : Fin 3 → ℂ :=
  ![damping * Complex.exp (-phase * Complex.I), 1, damping * Complex.exp (phase * Complex.I)]

/-- Summing the spin-one weights gives the cosine factor in the uncorrelated model. -/
theorem site_weight_sum (damping phase : ℂ) :
    (∑ i, siteWeight damping phase i) = 1 + 2 * damping * Complex.cos phase := by
  simp [siteWeight, Fin.sum_univ_three, Complex.cos, neg_mul]
  ring

/-- With independent sites, the normalized partition function is the
power of the normalized local factor. -/
theorem independent_partition (damping phase : ℂ) (sites : ℕ) :
    ((∑ configuration : Fin sites → Fin 3, ∏ i, siteWeight damping phase (configuration i)) /
      (3 : ℂ) ^ sites) = ((1 + 2 * damping * Complex.cos phase) / 3) ^ sites := by
  have product :
      (∑ configuration : Fin sites → Fin 3, ∏ i, siteWeight damping phase (configuration i)) =
        (∑ i, siteWeight damping phase i) ^ sites := by
    classical
    simpa only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.sum_prod_piFinset (ι := Fin sites) Finset.univ (fun _ x => siteWeight damping phase x))
  rw [product, site_weight_sum, div_pow]

end QatlibQuantumCircuits.IsingRb17
