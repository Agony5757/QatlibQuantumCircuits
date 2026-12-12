module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Unreduced grid indices and exact heterogeneous phase fusion

Cho, Cheng and Li, arXiv:2512.00682v2, Lemma 2 and Theorem 4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PhaseGrid26

open scoped BigOperators

/-- The exact rational turn associated to an unreduced index. -/
def turn (order : ℕ) (index : ℤ) : ℚ := (index : ℚ) / order

/-- Transport an unreduced index to a divisible grid order. -/
def liftIndex (order common : ℕ) (index : ℤ) : ℤ := ((common / order : ℕ) : ℤ) * index

/-- Transporting the index to a divisible positive grid preserves the rational turn
before taking a quotient by full turns. -/
theorem turn_lift_index {order common : ℕ} (ho : order ≠ 0) (hc : common ≠ 0)
    (divides : order ∣ common) (index : ℤ) :
    turn common (liftIndex order common index) = turn order index := by
  have scale : ((common / order : ℕ) : ℚ) * (order : ℚ) = common := by
    exact_mod_cast Nat.div_mul_cancel divides
  have hoq : (order : ℚ) ≠ 0 := by exact_mod_cast ho
  have hcq : (common : ℚ) ≠ 0 := by exact_mod_cast hc
  unfold turn liftIndex
  rw [Int.cast_mul, Int.cast_natCast]
  apply (div_eq_div_iff hcq hoq).2
  linear_combination (index : ℚ) * scale

/-- A finite collection of phases can be fused by adding lifted indices in any common
grid whose order is divisible by every original order. -/
theorem fuse_exact_turns {I : Type*} (labels : Finset I) (orders : I → ℕ) (indices : I → ℤ)
    (common : ℕ) (hc : common ≠ 0) (positive : ∀ i ∈ labels, orders i ≠ 0)
    (divides : ∀ i ∈ labels, orders i ∣ common) :
    turn common (∑ i ∈ labels, liftIndex (orders i) common (indices i)) =
      ∑ i ∈ labels, turn (orders i) (indices i) := by
  simp only [turn, Int.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => turn_lift_index (positive i hi) hc (divides i hi) _

/-- Exact emission on a positive target grid is possible precisely when the source order
divides the product of the target order and the unreduced index. -/
theorem target_grid_exact_iff {source target : ℕ} (hs : source ≠ 0) (ht : target ≠ 0) (index : ℤ) :
    (∃ m : ℤ, turn source index = turn target m) ↔ (source : ℤ) ∣ (target : ℤ) * index := by
  have hsq : (source : ℚ) ≠ 0 := by exact_mod_cast hs
  have htq : (target : ℚ) ≠ 0 := by exact_mod_cast ht
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have exactPhase := (div_eq_div_iff hsq htq).mp hm
    have eq : (index : ℤ) * (target : ℤ) = m * (source : ℤ) := by exact_mod_cast exactPhase
    simpa [mul_comm] using eq
  · rintro ⟨m, hm⟩
    refine ⟨m, (div_eq_div_iff hsq htq).mpr ?_⟩
    have eq : index * (target : ℤ) = m * (source : ℤ) := by simpa [mul_comm] using hm
    exact_mod_cast eq

end QatlibQuantumCircuits.PhaseGrid26
