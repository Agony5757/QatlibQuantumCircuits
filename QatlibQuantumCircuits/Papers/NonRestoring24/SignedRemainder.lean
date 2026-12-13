module

public import Mathlib.Data.Int.Basic

/-! Signed remainder invariant for one non-restoring division step. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.NonRestoring24

/-- Shift the signed remainder and bring down the next dividend bit. -/
def step (divisor remainder : ℤ) (bit : Bool) : ℤ :=
  if remainder < 0 then 2 * remainder + bit.toNat + divisor
  else 2 * remainder + bit.toNat - divisor

/-- The final conditional add turning a signed remainder into an unsigned remainder. -/
def restore (divisor remainder : ℤ) : ℤ :=
  if remainder < 0 then remainder + divisor else remainder

/-- For an integer signed remainder in the half-open interval from minus the divisor to the
divisor, a next bit preserves the interval. -/
theorem step_in_range (divisor remainder : ℤ) (bit : Bool)
    (hlo : -divisor ≤ remainder) (hhi : remainder < divisor) :
    -divisor ≤ step divisor remainder bit ∧ step divisor remainder bit < divisor := by
  unfold step
  split <;> cases bit <;> simp <;> omega

private theorem restore_eq_emod (divisor remainder : ℤ)
    (hlo : -divisor ≤ remainder) (hhi : remainder < divisor) :
    restore divisor remainder = remainder % divisor := by
  unfold restore
  split
  · rw [← Int.add_emod_right remainder divisor]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · exact (Int.emod_eq_of_lt (by omega) hhi).symm

/-- Normalizing the next signed remainder gives the canonical Euclidean remainder of twice the
prior normalized remainder plus the next bit. -/
theorem restore_step_eq_remainder (divisor remainder : ℤ) (bit : Bool)
    (hlo : -divisor ≤ remainder) (hhi : remainder < divisor) :
    restore divisor (step divisor remainder bit) =
      (2 * restore divisor remainder + bit.toNat) % divisor := by
  have bounds := step_in_range divisor remainder bit hlo hhi
  have hstep : step divisor remainder bit =
      2 * restore divisor remainder + bit.toNat - divisor := by
    by_cases hr : remainder < 0
    · simp [step, restore, hr]
      omega
    · simp [step, restore, hr]
  rw [restore_eq_emod divisor _ bounds.1 bounds.2, hstep, Int.sub_emod_right]

end QatlibQuantumCircuits.NonRestoring24
