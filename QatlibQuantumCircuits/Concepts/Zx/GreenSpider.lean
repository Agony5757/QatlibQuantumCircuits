module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic

/-! # Green spider matrices

A green spider is the sum of its all-zero and weighted all-one entries.
The matrix family includes nullary boundaries.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Zx

/-- An indicator for a computational basis vector with all wires equal. -/
def uniform {R : Type*} [Zero R] [One R] {n : ℕ} (bit : Bool) (wires : Fin n → Bool) : R :=
  if ∀ i, wires i = bit then 1 else 0

/-- Matrix semantics of a green spider with n input and m output
wires and an algebraic phase coefficient. -/
def green {R : Type*} [Semiring R] (n m : ℕ) (phase : R) :
    Matrix (Fin m → Bool) (Fin n → Bool) R :=
  fun row col => uniform false row * uniform false col +
    phase * (uniform true row * uniform true col)

/-- A green spider whose single output uses Bool as its wire basis. -/
def toWire {R : Type*} [Semiring R] (n : ℕ) (phase : R) :
    Matrix Bool (Fin n → Bool) R :=
  fun row col => if row then phase * uniform true col else uniform false col

/-- A green spider whose single input uses Bool as its wire basis. -/
def fromWire {R : Type*} [Semiring R] (m : ℕ) (phase : R) :
    Matrix (Fin m → Bool) Bool R :=
  fun row col => if col then phase * uniform true row else uniform false row

/-- The phase gate is the one-wire green spider in the Boolean basis. -/
def wire {R : Type*} [Zero R] [One R] (phase : R) : Matrix Bool Bool R :=
  Matrix.diagonal (fun bit => if bit then phase else 1)

end QatlibQuantumCircuits.Zx
