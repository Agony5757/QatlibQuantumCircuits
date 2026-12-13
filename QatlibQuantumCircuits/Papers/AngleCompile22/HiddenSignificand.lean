module

public import Mathlib.Data.Nat.Basic

/-! Binary precision and recovery of a hidden leading significand bit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.AngleCompile22

/-- Restore the hidden one above the stored significand tail. -/
def restoreLeading (tailBits tail : ℕ) : ℕ := 2 ^ tailBits + tail

/-- With a valid tail, restoring the fixed leading bit gives that bit as the high quotient and
preserves the whole stored tail. -/
theorem hidden_bit_roundtrip (tailBits tail : ℕ) (h : tail < 2 ^ tailBits) :
    restoreLeading tailBits tail / 2 ^ tailBits = 1 ∧
      restoreLeading tailBits tail % 2 ^ tailBits = tail := by
  unfold restoreLeading
  rw [show 2 ^ tailBits + tail = tail + 2 ^ tailBits * 1 by simp [Nat.add_comm],
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  simp

/-- The recovered integer significand occupies exactly the interval associated with the
required leading bit. -/
theorem significand_range (tailBits tail : ℕ) (h : tail < 2 ^ tailBits) :
    2 ^ tailBits ≤ restoreLeading tailBits tail ∧ restoreLeading tailBits tail < 2 ^ (tailBits + 1) := by
  rw [restoreLeading, Nat.pow_succ]
  omega

end QatlibQuantumCircuits.AngleCompile22
