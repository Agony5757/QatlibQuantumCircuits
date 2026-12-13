module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.NormNum

/-! # Native iSCZ phase cancellation on basis labels

arXiv:2306.10250v2, Eqs. (3)–(5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.NativeQram23

/-- The phase of iSCZ on each pair of live input bits. -/
def nativePhase (a b : Bool) : ℂ := Complex.I ^ (a.toNat + b.toNat)

/-- The local S-adjoint operation on one computational-basis wire. -/
def adjointS (a : Bool) : ℂ := if a then -Complex.I else 1

/-- Applying the two local inverse phases before iSCZ gives exactly the
phase-free swap on every basis input. -/
theorem correct_before (a b : Bool) :
    adjointS a * adjointS b * nativePhase a b = 1 := by
  cases a <;> cases b <;>
    norm_num [adjointS, nativePhase, Bool.toNat, pow_succ, Complex.I_mul_I, mul_assoc]

/-- Applying the two local inverse phases in the swapped wire order
after iSCZ also gives the phase-free swap. -/
theorem correct_after (a b : Bool) :
    nativePhase a b * (adjointS b * adjointS a) = 1 := by
  rw [mul_comm (adjointS b), mul_comm (nativePhase a b)]
  exact correct_before a b

end QatlibQuantumCircuits.NativeQram23
