module

public import Mathlib.Data.Int.Basic

/-! # Two-orbital Jordan–Wigner signs

The coupled-cluster synthesis article arXiv:2601.07890v4, §IV, Eqs. (9)–(11),
uses the preceding occupation parity to enforce fermionic anticommutation.
A basis action records its signed coefficient and the new occupation bits.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FermionJw26

/-- Occupation basis of the first two orbitals. -/
abbrev Occupation := Bool × Bool

/-- The first creation operator has no preceding parity string. -/
def createFirst (x : Occupation) : ℤ × Occupation :=
  (if x.1 then 0 else 1, (true, x.2))

/-- The second creation operator picks up the parity of the first orbital. -/
def createSecond (x : Occupation) : ℤ × Occupation :=
  (if x.2 then 0 else if x.1 then -1 else 1, (x.1, true))

/-- Compose two signed basis actions in execution order, multiplying their
coefficients and retaining the final occupation. -/
def compose (after before : Occupation → ℤ × Occupation) (x : Occupation) :
    ℤ × Occupation :=
  let middle := before x
  let final := after middle.2
  (middle.1 * final.1, final.2)

/-- Exchanging the two Jordan–Wigner creation operators reverses the signed
coefficient on every occupation basis state. -/
theorem creation_anticommutes (x : Occupation) :
    (compose createFirst createSecond x).1 = -(compose createSecond createFirst x).1 ∧
    (compose createFirst createSecond x).2 = (compose createSecond createFirst x).2 := by
  rcases x with ⟨first, second⟩
  cases first <;> cases second <;> decide

end QatlibQuantumCircuits.FermionJw26
