module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Symbolic equivalence by composing a circuit with inverse gates

Lau et al., arXiv:2405.07197v3, §IV, Verification and testing.
A reverse traversal includes inversion of each gate for general group semantics.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Qsyn24

/-- Read the gates backwards and invert each gate. -/
def inverseWord {G : Type*} [Group G] (word : List G) : List G :=
  word.reverse.map fun g => g⁻¹

/-- The inverse gate word evaluates to the inverse of the original product. -/
theorem inverseWord_prod {G : Type*} [Group G] (word : List G) :
    (inverseWord word).prod = word.prod⁻¹ := by
  induction word with
  | nil => simp [inverseWord]
  | cons g rest ih =>
    rw [inverseWord, List.reverse_cons, List.map_append, List.prod_append]
    change (inverseWord rest).prod * [g⁻¹].prod = (g :: rest).prod⁻¹
    simp only [List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

/-- Appending the inverse word of a candidate reduces to identity exactly when
the two original circuit words have the same semantic product. -/
theorem equivalence_iff {G : Type*} [Group G] (a b : List G) :
    (a ++ inverseWord b).prod = 1 ↔ a.prod = b.prod := by
  rw [List.prod_append, inverseWord_prod, mul_inv_eq_one]

end QatlibQuantumCircuits.Qsyn24
