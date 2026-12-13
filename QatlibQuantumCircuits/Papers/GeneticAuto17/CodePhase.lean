module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-! # Phase gate on the two-state adder code

arXiv:1709.07409v2, Eq. (1) and the phase-gate example in §III.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GeneticAuto17

/-- The retained computational-basis labels of the three wires. -/
abbrev Label := Bool × Bool × Bool

/-- The code subspace uses the two input words 00 and 11 with ancilla zero. -/
def sourceLabel (b : Bool) : Label := (b, b, false)

/-- A basis permutation agreeing with the adder on these code labels.
The unaffected basis labels outside the code are irrelevant to the theorem. -/
def codeEncoder : Equiv.Perm Label :=
  Equiv.swap (true, true, false) (false, false, true)

/-- Both code words have the same memory bits and the compressed bit
stores which of the two code words was encoded. -/
theorem code_labels (b : Bool) : codeEncoder (sourceLabel b) = (false, false, b) := by
  cases b <;> simp [codeEncoder, sourceLabel, Equiv.swap_apply_def]

/-- A phase on the compressed one branch produces the desired logical
phase on the code and inverse decoding restores its original three labels. -/
theorem decode_code_phase (b : Bool) (phase amplitude : ℂ) :
    (codeEncoder.symm (codeEncoder (sourceLabel b)),
      (if (codeEncoder (sourceLabel b)).2.2 then phase else 1) * amplitude) =
      (sourceLabel b, (if b then phase else 1) * amplitude) := by
  rw [codeEncoder.symm_apply_apply, code_labels]

end QatlibQuantumCircuits.GeneticAuto17
