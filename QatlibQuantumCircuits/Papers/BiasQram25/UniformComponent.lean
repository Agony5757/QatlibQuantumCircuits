module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform component and complementary bias weights of the exact-weight QRAM ensemble. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.BiasQram25

/-- The sign mean of a Boolean memory on a finite address set. -/
noncomputable def signMean {α : Type*} (addresses : Finset α) (data : α → Bool) : ℝ :=
  (∑ a ∈ addresses, if data a = true then (-1 : ℝ) else 1) / addresses.card

/-- For any nonempty finite address collection the normalized sum of signs is one minus twice
the fraction of ones. -/
theorem signMean_eq_bias {α : Type*} (addresses : Finset α) (data : α → Bool)
    (h : (addresses.card : ℝ) ≠ 0) :
    signMean addresses data = 1 - 2 * ((addresses.filter fun a => data a = true).card : ℝ) /
      addresses.card := by
  have sign : ∀ a : α, (if data a = true then (-1 : ℝ) else 1) =
      1 - 2 * (if data a = true then (1 : ℝ) else 0) := by
    intro a
    cases data a
    · simp
    · simp
      ring
  simp only [signMean, sign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_one, Finset.sum_boole]
  field_simp

/-- The two displayed scalar spectral weights coincide under exchanging the two Boolean
values. -/
theorem complement_spectral_weights (n p : ℝ) :
    (1 - 2 * (1 - p)) ^ 2 = (1 - 2 * p) ^ 2 ∧
      (1 - (1 - 2 * (1 - p)) ^ 2) / (n - 1) = (1 - (1 - 2 * p) ^ 2) / (n - 1) := by
  have h : (1 - 2 * (1 - p)) ^ 2 = (1 - 2 * p) ^ 2 := by ring
  exact ⟨h, by rw [h]⟩

end QatlibQuantumCircuits.BiasQram25
