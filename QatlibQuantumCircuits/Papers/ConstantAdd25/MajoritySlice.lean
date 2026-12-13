module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Int.Basic

/-! Constant-wire majority and resource identities for the specialized adder. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.ConstantAdd25

/-- Majority carry used before specializing the first operand bit. -/
def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- The fixed zero and one operand cases give AND and OR respectively on the variable bit and
carry. -/
theorem specialize_majority (b carry : Bool) :
    majority false b carry = (b && carry) ∧ majority true b carry = (b || carry) := by
  cases b <;> cases carry <;> decide

/-- For an odd operand the low sum bit complements the input low bit and its carry is the
original bit. -/
theorem odd_low_bit (b : Bool) :
    (Bool.xor true b, majority true b false) = (!b, b) := by
  cases b <;> rfl

/-- The two stated groups of gates give the controlled T-count formula by exact integer
arithmetic. -/
theorem controlled_t_count (width : ℤ) :
    4 * (width - 2) + 7 * (width - 1) = 11 * width - 15 := by
  omega

end QatlibQuantumCircuits.ConstantAdd25
