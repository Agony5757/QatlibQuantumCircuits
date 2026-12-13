module

public import Mathlib.Data.Bool.Basic

/-! Bit mismatch conditions for the XOR-only approximate adder. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.ApproxCnot24

/-- AQA2 keeps only the XOR from the ordinary sum bit. -/
def approximate (a b : Bool) : Bool := a ^^ b

/-- For each combination of operand and incoming bits, the approximate and exact sum bits
agree precisely when the carry is zero. -/
theorem sum_bit_correct_iff (a b carry : Bool) :
    approximate a b = ((a ^^ b) ^^ carry) ↔ carry = false := by
  cases a <;> cases b <;> cases carry <;> decide

/-- For arbitrary bit-index sets the difference mask between the two outputs equals the
omitted carry function. -/
theorem discrepancy_mask {I : Type*} (a b carry : I → Bool) :
    (fun i => approximate (a i) (b i) ^^ ((a i ^^ b i) ^^ carry i)) = carry := by
  funext i
  cases a i <;> cases b i <;> cases carry i <;> rfl

end QatlibQuantumCircuits.ApproxCnot24
