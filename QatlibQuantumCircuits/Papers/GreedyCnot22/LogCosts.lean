module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.RowCosts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Minima of the four row-cost objectives

Goubault de Brugière et al., arXiv:2201.06508v1, §5. The logarithm is
evaluated at a strictly positive row weight, even when the inverse
matrix contributes to the cost.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A : Matrix (Fin n) (Fin n) (ZMod 2)}

/-- The h_prod objective, using the natural logarithm of each row weight. -/
noncomputable def logCost (A : Mat) : ℝ := ∑ i, Real.log (rowWeight A i)

/-- The minimum of the logarithmic objective is zero. Invertibility rules
out the log-zero boundary and forces the positions of the ones to be distinct. -/
theorem log_minimum (inv : IsUnit A) :
    0 ≤ logCost A ∧ (logCost A = 0 ↔ ∃ σ, A = perm σ) := by
  have pos (i : Fin n) (_ : i ∈ univ) : 0 ≤ Real.log (rowWeight A i) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ rowWeight A i from row_weight_pos inv i)
  refine ⟨sum_nonneg pos, ?_, ?_⟩
  · intro zero
    apply permutation_of_weights inv
    intro i
    by_contra ne
    have gt : 1 < rowWeight A i := lt_of_le_of_ne (row_weight_pos inv i) (Ne.symm ne)
    have strict : 0 < logCost A := sum_pos' pos ⟨i, mem_univ _, Real.log_pos (by exact_mod_cast gt)⟩
    exact strict.ne zero.symm
  · rintro ⟨σ, rfl⟩
    simp [logCost, perm_weight]

/-- Including the inverse changes the minimum entry count to 2n and leaves
the minimum logarithmic cost at zero. Both minima characterize the same
permutation matrices as their one-sided counterparts. -/
theorem combined_minima (inv : IsUnit A) :
    let N : Mat := ↑inv.unit⁻¹
    2 * n ≤ entries A + entries N ∧ 0 ≤ logCost A + logCost N ∧
    (entries A + entries N = 2 * n ↔ ∃ σ, A = perm σ) ∧
    (logCost A + logCost N = 0 ↔ ∃ σ, A = perm σ) := by
  intro N
  have other : IsUnit N := (inv.unit⁻¹).isUnit
  obtain ⟨ga, ea⟩ := entries_minimum inv
  obtain ⟨gb, eb⟩ := entries_minimum other
  obtain ⟨pa, la⟩ := log_minimum inv
  obtain ⟨pb, lb⟩ := log_minimum other
  have back : (∃ σ, A = perm σ) → ∃ σ, N = perm σ := by
    rintro ⟨σ, hσ⟩
    have eq : N * A = 1 := inv.unit.inv_val
    rw [hσ] at eq
    refine ⟨σ.symm, ?_⟩
    calc
      N = N * (perm σ * perm σ.symm) := by rw [perm_cancel, mul_one]
      _ = perm σ.symm := by rw [← mul_assoc, eq, one_mul]
  refine ⟨by omega, add_nonneg pa pb, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro eq
    exact ea.mp (by omega)
  · intro h
    rw [ea.mpr h, eb.mpr (back h), two_mul]
  · intro h
    exact la.mp (le_antisymm ((le_add_of_nonneg_right pb).trans h.le) pa)
  · intro h
    rw [la.mpr h, lb.mpr (back h), zero_add]

end QatlibQuantumCircuits.GreedyCnot22
