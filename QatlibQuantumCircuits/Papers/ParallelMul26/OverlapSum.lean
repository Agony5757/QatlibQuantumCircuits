module

public import Mathlib.Data.Nat.Basic

/-! The shifted merge in the parallel partial-product tree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.ParallelMul26

/-- The word remainder below the supplied shift is unchanged by adding the shifted high term. -/
theorem copy_low_suffix (width low high : ℕ) :
    (low + 2 ^ width * high) % 2 ^ width = low % 2 ^ width :=
  Nat.add_mul_mod_self_left low (2 ^ width) high

/-- The upper quotient equals the old upper quotient plus the high term. -/
theorem overlap_quotient (width low high : ℕ) :
    (low + 2 ^ width * high) / 2 ^ width = low / 2 ^ width + high :=
  Nat.add_mul_div_left low high (Nat.two_pow_pos width)

/-- The copied suffix, overlap remainder and propagated upper carry exactly reconstruct the
shifted sum. -/
theorem merge_with_carry (shift overlap low high : ℕ) :
    low + 2 ^ shift * high =
      low % 2 ^ shift + 2 ^ shift * ((low / 2 ^ shift + high) % 2 ^ overlap) +
        2 ^ (shift + overlap) * ((low / 2 ^ shift + high) / 2 ^ overlap) := by
  let upper := low / 2 ^ shift + high
  have hlow : low + 2 ^ shift * high = low % 2 ^ shift + 2 ^ shift * upper := by
    rw [show upper = low / 2 ^ shift + high from rfl, Nat.mul_add,
      ← Nat.add_assoc, Nat.mod_add_div]
  have hupper := congrArg (fun x => 2 ^ shift * x) (Nat.mod_add_div upper (2 ^ overlap))
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add] at hupper
  rw [hlow, Nat.add_assoc]
  exact congrArg (low % 2 ^ shift + ·) hupper.symm

end QatlibQuantumCircuits.ParallelMul26
