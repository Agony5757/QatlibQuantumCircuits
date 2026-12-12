module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Field.Power

/-! # The geometric estimate for a contracting remainder

Chen and collaborators, arXiv:2203.12703v2, Theorem 8 and its spectral-block proof.
-/

@[expose] public section

namespace QatlibQuantumCircuits.UniversalRb22

/-- An invariant contractive remainder has a geometric norm bound at every depth. -/
theorem remainder_iterate_le {V : Type*} [NormedAddCommGroup V]
    (step : V → V) (rate : ℝ) (nonnegative : 0 ≤ rate)
    (contractive : ∀ v, ‖step v‖ ≤ rate * ‖v‖) (v : V) (m : ℕ) :
    ‖step^[m] v‖ ≤ rate ^ m * ‖v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (contractive _).trans (mul_le_mul_of_nonneg_left ih nonnegative)

/-- Composing with a bounded observation preserves the rate and adds its prefactor. -/
theorem observed_remainder_le {V : Type*} [NormedAddCommGroup V]
    (step : V → V) (observe : V → ℝ) (rate prefactor : ℝ)
    (hr : 0 ≤ rate) (hp : 0 ≤ prefactor)
    (contractive : ∀ v, ‖step v‖ ≤ rate * ‖v‖)
    (bounded : ∀ v, |observe v| ≤ prefactor * ‖v‖) (v : V) (m : ℕ) :
    |observe (step^[m] v)| ≤ (prefactor * ‖v‖) * rate ^ m := by
  calc
    _ ≤ prefactor * ‖step^[m] v‖ := bounded _
    _ ≤ prefactor * (rate ^ m * ‖v‖) :=
      mul_le_mul_of_nonneg_left (remainder_iterate_le step rate hr contractive v m) hp
    _ = _ := by rw [mul_comm (rate ^ m) ‖v‖, ← mul_assoc]

end QatlibQuantumCircuits.UniversalRb22
