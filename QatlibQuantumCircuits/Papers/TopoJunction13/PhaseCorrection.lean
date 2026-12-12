module

public import Mathlib.Basic.Complex.Basic

/-! # Correcting the measured logical CNOT junction

Paler et al., arXiv:1302.5182v1, §III.A, Eq. (3) and Figure 5.
The common measurement normalization factor is omitted on both sides.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TopoJunction13

/-- The relative sign of an X-basis measurement outcome on the propagated control branch. -/
def outcomeSign (outcome control : Bool) : ℂ :=
  if outcome && control then -1 else 1

/-- The surviving two-wire amplitudes after the junction: the target branch is
selected by the inverse CNOT, and an X-basis sign is attached to the control. -/
def measured (outcome : Bool) (a : Bool → Bool → ℂ) (control target : Bool) : ℂ :=
  outcomeSign outcome control * a control (Bool.xor control target)

/-- Applying the conditional phase correction removes the measurement sign and
leaves the logical CNOT amplitude action. -/
theorem correct_junction (outcome : Bool) (a : Bool → Bool → ℂ) (control target : Bool) :
    outcomeSign outcome control * measured outcome a control target =
      a control (Bool.xor control target) := by
  cases outcome <;> cases control <;> simp [outcomeSign, measured]

end QatlibQuantumCircuits.TopoJunction13
