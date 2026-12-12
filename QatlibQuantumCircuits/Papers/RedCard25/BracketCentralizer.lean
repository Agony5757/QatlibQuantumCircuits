module

public import Mathlib.Algebra.Ring.Commute

/-! # The commutation constraints in reductive Cartan decomposition

The RedCarD study arXiv:2512.06070v1, §II, Lemma 1, uses closure of
the subspaces commuting with the already processed operators.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RedCard25

/-- Every constraint commuting with two operators also commutes with
their commutator. -/
theorem commute_bracket {A : Type*} [Ring A] (constraints : Set A) (x y : A)
    (hx : ∀ z ∈ constraints, Commute x z) (hy : ∀ z ∈ constraints, Commute y z) :
    ∀ z ∈ constraints, Commute (x * y - y * x) z := by
  intro z member
  exact ((hx z member).mul_left (hy z member)).sub_left
    ((hy z member).mul_left (hx z member))

end QatlibQuantumCircuits.RedCard25
