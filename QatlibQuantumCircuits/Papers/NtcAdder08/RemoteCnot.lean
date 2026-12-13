module

public import Mathlib.Data.Bool.Basic

/-! # Remote CNOT from four nearest-neighbor operations

Choi and Van Meter, arXiv:0809.4317v5, §2.2, Eq. (1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.NtcAdder08

/-- Nearest-neighbor CNOT from the first wire to the second. -/
def cnotAB (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (s.1, Bool.xor s.2.1 s.1, s.2.2)

/-- Nearest-neighbor CNOT from the second wire to the third. -/
def cnotBC (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (s.1, s.2.1, Bool.xor s.2.2 s.2.1)

/-- The left-to-right order in the four-gate word of Eq. (1). -/
def chain (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  cnotBC (cnotAB (cnotBC (cnotAB s)))

/-- Two adjacent pairs implement a CNOT from the first wire to the
third and restore the intermediate bit, including arbitrary initial data. -/
theorem chain_eq_remote (a b c : Bool) :
    chain (a, b, c) = (a, b, Bool.xor c a) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The logical remote operation is reversible using the same word. -/
theorem chain_involutive (a b c : Bool) : chain (chain (a, b, c)) = (a, b, c) := by
  rw [chain_eq_remote, chain_eq_remote]
  cases a <;> cases c <;> rfl

end QatlibQuantumCircuits.NtcAdder08
