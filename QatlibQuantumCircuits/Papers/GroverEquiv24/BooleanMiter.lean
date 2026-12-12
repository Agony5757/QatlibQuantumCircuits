module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-! # The Boolean miter for equivalence checking

Quetschlich et al., arXiv:2408.14539v1, §III.A and Fig. 3.
The miter combines the exclusive OR of each pair of outputs.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GroverEquiv24

/-- OR together the mismatches between each designated output pair. -/
def miter {Input Output : Type*} [Fintype Output]
    (left right : Input → Output → Bool) (x : Input) : Bool :=
  Finset.univ.sup (fun wire => left x wire ^^ right x wire)

/-- A true miter output gives an actual differing output coordinate. -/
theorem miter_true_iff {Input Output : Type*} [Fintype Output]
    (left right : Input → Output → Bool) (x : Input) :
    miter left right x = true ↔ ∃ wire, left x wire ≠ right x wire := by
  have zero : miter left right x = false ↔ ∀ wire, left x wire = right x wire := by
    change Finset.univ.sup (fun wire => left x wire ^^ right x wire) = ⊥ ↔ _
    rw [Finset.sup_eq_bot_iff]
    simp
  rw [← Bool.not_eq_false, zero]
  push Not
  rfl

/-- A miter vanishes on every input exactly when the two circuit
functions agree. -/
theorem miter_false_iff {Input Output : Type*} [Fintype Output]
    (left right : Input → Output → Bool) :
    (∀ x, miter left right x = false) ↔ left = right := by
  simp only [← Bool.not_eq_true, miter_true_iff, not_exists, not_not]
  exact ⟨fun h => funext fun x => funext (h x), fun h x wire => congrFun (congrFun h x) wire⟩

end QatlibQuantumCircuits.GroverEquiv24
