module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity

/-! # Expanding the parity sign into products of selected bit indicators

Munson, Coecke and Wang, arXiv:1910.06818v3, Theorem 5.1 and the Boolean
arithmetic used for the spider-nest identities.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpiderNest21

open scoped BigOperators

/-- The integer indicator of a selected Boolean input. -/
def bitValue (b : Bool) : ℤ := if b then 1 else 0

/-- The product of the local parity signs is minus one to the number of active inputs. -/
theorem parity_sign_product {V : Type*} (labels : Finset V) (bits : V → Bool) :
    (∏ i ∈ labels, (1 + (-2) * bitValue (bits i))) = (-1 : ℤ) ^ (labels.filter (fun i => bits i = true)).card := by
  classical
  induction labels using Finset.induction_on with
  | empty => simp
  | insert i s fresh ih =>
      rw [Finset.prod_insert fresh, ih]
      cases h : bits i <;> simp [bitValue, h, Finset.filter_insert, fresh, pow_succ, mul_comm]

/-- The total parity sign expands into an exact sum of products of the Boolean subsets. -/
theorem parity_subset_expansion {V : Type*} (labels : Finset V) (bits : V → Bool) :
    (-1 : ℤ) ^ (labels.filter (fun i => bits i = true)).card =
      ∑ s ∈ labels.powerset, ∏ i ∈ s, (-2) * bitValue (bits i) := by
  rw [← parity_sign_product labels bits, Finset.prod_one_add]

end QatlibQuantumCircuits.SpiderNest21
