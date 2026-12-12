module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Binary cancellation of overlapping Pauli web highlights

Bombin, Litinski, Nickerson, Pastawski and Roberts, arXiv:2303.08829v3,
§3, the even-parity clauses for phase-free web highlights.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FaultTolZx24

/-- A same-colour highlight assignment satisfying the even incidence condition at
each specified node. -/
def EvenIncidence {Node Wire : Type*} (incident : Node → Finset Wire) (web : Wire → ZMod 2) : Prop :=
  ∀ n, ∑ w ∈ incident n, web w = 0

/-- The sum of two highlights satisfying the same local parity checks satisfies them too. -/
theorem even_incidence_add {Node Wire : Type*} {incident : Node → Finset Wire} {a b : Wire → ZMod 2}
    (ha : EvenIncidence incident a) (hb : EvenIncidence incident b) :
    EvenIncidence incident (a + b) := by
  intro n
  simp [Finset.sum_add_distrib, ha n, hb n]

/-- At a wire highlighted by both inputs, the combined highlight cancels. -/
theorem overlap_cancels {Wire : Type*} (a b : Wire → ZMod 2) (w : Wire)
    (ha : a w = 1) (hb : b w = 1) : (a + b) w = 0 := by
  simpa [ha, hb] using (show (1 : ZMod 2) + 1 = 0 by decide)

end QatlibQuantumCircuits.FaultTolZx24
