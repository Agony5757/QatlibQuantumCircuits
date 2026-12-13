module

public import Mathlib.Data.Bool.Basic

/-! # Ripple-carry majority and unmajority-add

Cuccaro and collaborators, arXiv:quant-ph/0410184v1, Figs. 1–3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CuccaroRipple04

/-- Two CNOTs followed by the Toffoli in the MAJ gadget. -/
def majGate (cin b a : Bool) : Bool × Bool × Bool :=
  let c' := Bool.xor cin a
  let b' := Bool.xor b a
  (c', b', Bool.xor a (c' && b'))

/-- The two-CNOT unmajority gadget acts on the transformed wires. -/
def umaGate (wire : Bool × Bool × Bool) : Bool × Bool × Bool :=
  let a := Bool.xor wire.2.2 (wire.1 && wire.2.1)
  let cin := Bool.xor wire.1 a
  (cin, Bool.xor wire.2.1 cin, a)

/-- MAJ places the majority carry on the last wire and leaves the two
XOR records available for subsequent uncomputation. -/
theorem maj_carry (cin b a : Bool) :
    majGate cin b a =
      (Bool.xor cin a, Bool.xor b a, Bool.xor (Bool.xor (a && b) (a && cin)) (b && cin)) := by
  cases cin <;> cases b <;> cases a <;> rfl

/-- UMA recovers the input carry and first addend and writes the sum bit. -/
theorem uma_restores_and_adds (cin b a : Bool) :
    umaGate (majGate cin b a) = (cin, Bool.xor (Bool.xor a b) cin, a) := by
  cases cin <;> cases b <;> cases a <;> rfl

end QatlibQuantumCircuits.CuccaroRipple04
