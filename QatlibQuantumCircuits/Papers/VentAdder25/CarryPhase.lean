module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Int.Basic

/-! # Phase record from X measurement and carry-controlled kickback

arXiv:2507.23079v1, §§2.2–2.3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.VentAdder25

/-- The phase sign of a computational-basis bit. -/
def signBit (b : Bool) : ℤ := if b then -1 else 1

/-- The removal outcome contributes the phase only on a live carry equal to one. -/
def ventPhase (negativeOutcome carry : Bool) : ℤ := signBit (negativeOutcome && carry)

/-- The same conditional phase corrects the one-bit measurement phase
for both measurement outcomes and either carry. -/
theorem vent_correction (negativeOutcome carry : Bool) :
    ventPhase negativeOutcome carry * ventPhase negativeOutcome carry = 1 := by
  cases negativeOutcome <;> cases carry <;> decide

/-- Two interleaved phase flips and carry-controlled XORs implement
a phase on the control while restoring the arbitrary target bit. -/
theorem carry_phase_kickback (carry target : Bool) :
    (Bool.xor (Bool.xor target carry) carry,
      signBit target * signBit (Bool.xor target carry)) =
      (target, signBit carry) := by
  cases carry <;> cases target <;> decide

end QatlibQuantumCircuits.VentAdder25
