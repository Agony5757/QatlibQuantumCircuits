module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card

/-! # Moments from independent measurement copies

Nakata and collaborators, arXiv:2102.12617v3, Eq. (33) and the higher-order readout protocol.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DesignRb21

open scoped BigOperators

/-- For each fixed circuit, the product readout over independent repeats
has expectation equal to the corresponding power of the one-copy expectation. -/
theorem independent_copy_moment {X : Type*} [Fintype X]
    (mass value : X → ℝ) (copies : ℕ) :
    (∑ record : Fin copies → X, ∏ j, mass (record j) * value (record j)) =
      (∑ x, mass x * value x) ^ copies := by
  classical
  simpa only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.sum_prod_piFinset (ι := Fin copies) Finset.univ (fun _ x => mass x * value x))

/-- Averaging over an external ensemble of circuits gives the moment by
averaging those conditional independent-copy products. -/
theorem averaged_copy_moment {I X : Type*} [Fintype I] [Fintype X]
    (weight : I → ℝ) (mass value : I → X → ℝ) (copies : ℕ) :
    (∑ i, weight i * (∑ record : Fin copies → X, ∏ j, mass i (record j) * value i (record j))) =
      ∑ i, weight i * (∑ x, mass i x * value i x) ^ copies := by
  simp only [independent_copy_moment]

end QatlibQuantumCircuits.DesignRb21
