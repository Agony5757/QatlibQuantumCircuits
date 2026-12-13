module

public import Mathlib.Data.Bool.Basic

/-! The Peres gate and its inverse as ordered products of reversible Boolean gates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.ToffoliCost11

/-- Toffoli before CNOT on the shared input control wire. -/
def peres (a b c : Bool) : Bool × Bool × Bool :=
  (a, b ^^ a, c ^^ (a && b))

/-- The reverse gate order uses the restored second bit for the Toffoli control. -/
def inversePeres (a b c : Bool) : Bool × Bool × Bool :=
  let restored := b ^^ a
  (a, restored, c ^^ (a && restored))

/-- Reversing the two gates after the forward order restores every Boolean input. -/
theorem inverse_peres (a b c : Bool) :
    let out := peres a b c
    inversePeres out.1 out.2.1 out.2.2 = (a, b, c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The forward order also restores every Boolean input following the reverse order. -/
theorem peres_inverse (a b c : Bool) :
    let out := inversePeres a b c
    peres out.1 out.2.1 out.2.2 = (a, b, c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The forward and reverse orders differ on the basis input with the first wire one and the
other wires zero. -/
theorem peres_not_involutive : peres true false false ≠ inversePeres true false false := by
  decide

end QatlibQuantumCircuits.ToffoliCost11
