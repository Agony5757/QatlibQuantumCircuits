module

public import Mathlib.Data.Bool.Basic

/-! Shared-target and shared-control commutation in the Boolean basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.CommuteMap19

/-- The first wire controls a CNOT on the second wire. -/
def firstPair (a b c : Bool) : Bool × Bool × Bool := (a, b ^^ a, c)

/-- The first wire controls a CNOT on the third wire. -/
def firstThird (a b c : Bool) : Bool × Bool × Bool := (a, b, c ^^ a)

/-- The second wire controls a CNOT on the third wire. -/
def secondThird (a b c : Bool) : Bool × Bool × Bool := (a, b, c ^^ b)

/-- For every Boolean basis label the common-control pair has the same resulting label in both
orders. -/
theorem shared_control (a b c : Bool) :
    let p := firstPair a b c
    let q := firstThird a b c
    firstThird p.1 p.2.1 p.2.2 = firstPair q.1 q.2.1 q.2.2 := rfl

/-- For arbitrary Boolean labels, the two independent controls toggle a shared target in
either order with the same result. -/
theorem shared_target (a b c : Bool) :
    let p := firstThird a b c
    let q := secondThird a b c
    secondThird p.1 p.2.1 p.2.2 = firstThird q.1 q.2.1 q.2.2 := by
  cases a <;> cases b <;> cases c <;> rfl

end QatlibQuantumCircuits.CommuteMap19
