module

public import Mathlib.Data.Bool.Basic

/-! # Local reversible step on the binary-tree walk

arXiv:2008.13365v3, §2, Eqs. (2.1)–(2.3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.WalkQram20

/-- The parent and the two children in one local step. -/
inductive Node
  | parent
  | left
  | right

/-- Starting at the parent, follow chirality. At a child, return only
if its branch matches the chirality. -/
def step : Node × Bool → Node × Bool
  | (.parent, false) => (.left, false)
  | (.parent, true) => (.right, true)
  | (.left, false) => (.parent, false)
  | (.right, true) => (.parent, true)
  | (.left, true) => (.left, true)
  | (.right, false) => (.right, false)

/-- The source's six-state step is a reversible permutation. -/
theorem step_involutive (input : Node × Bool) : step (step input) = input := by
  rcases input with ⟨n, c⟩
  cases n <;> cases c <;> rfl

/-- A walker on the other branch does not participate in the move. -/
theorem incompatible_child_stays :
    step (.left, true) = (.left, true) ∧ step (.right, false) = (.right, false) :=
  ⟨rfl, rfl⟩

end QatlibQuantumCircuits.WalkQram20
