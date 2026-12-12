module

public import Mathlib.Algebra.Ring.Basic

/-! # Normalized controlled states under sum and pointwise product

Jeandel, Perdrix and Vilmart, arXiv:1805.05296v1, §3.2, Lemma 2.
In matrix semantics the zero-control branch is the all-ones state.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GenericZx18

/-- The controlled vector with payload on the one branch. -/
def controlled {R V : Type*} [One R] (payload : V → R) (bit : Bool) (i : V) : R :=
  if bit then payload i else 1

/-- Pointwise product of controlled vectors agrees with the controlled
vector of their pointwise payload product. -/
theorem controlled_product {R V : Type*} [Monoid R] (first second : V → R)
    (bit : Bool) (i : V) :
    controlled (fun j => first j * second j) bit i =
      controlled first bit i * controlled second bit i := by
  cases bit <;> simp [controlled]

/-- The normalized sum combines the one branches while preserving the
all-ones zero branch. -/
theorem controlled_sum {R V : Type*} [Ring R] (first second : V → R)
    (bit : Bool) (i : V) :
    controlled (fun j => first j + second j) bit i =
      controlled first bit i + controlled second bit i - controlled (fun _ : V => 0) bit i := by
  cases bit <;> simp [controlled]

end QatlibQuantumCircuits.GenericZx18
