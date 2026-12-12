module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

/-! # Coherent branch averaging in the uniform control state

Miguel-Ramiro, Pirker and Dür, arXiv:2010.13810v2, §II A, steps (i)–(iv) and Eq. (3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CoherentRb21

open scoped BigOperators

/-- The uniform control overlap weights each resolved branch by the inverse
of the number of branches. -/
noncomputable def branchAmplitude {I : Type*} [Fintype I] (amplitude : I → ℂ) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ i, amplitude i

/-- The coherent overlap probability includes the cross terms between all
ordered pairs of branches. -/
theorem coherent_branch_pairs {I : Type*} [Fintype I] (amplitude : I → ℂ) :
    branchAmplitude amplitude * star (branchAmplitude amplitude) =
      (Fintype.card I : ℂ)⁻¹ ^ 2 *
        ∑ i, ∑ j, amplitude i * star (amplitude j) := by
  have realNorm : star ((Fintype.card I : ℂ)⁻¹) = (Fintype.card I : ℂ)⁻¹ := by simp
  have sumStar : star (∑ i, amplitude i) = ∑ i, star (amplitude i) :=
    map_sum (starRingEnd ℂ) amplitude Finset.univ
  calc
    _ = (Fintype.card I : ℂ)⁻¹ ^ 2 * ((∑ i, amplitude i) * ∑ j, star (amplitude j)) := by
      rw [branchAmplitude, star_mul, realNorm, sumStar]
      ring
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

end QatlibQuantumCircuits.CoherentRb21
