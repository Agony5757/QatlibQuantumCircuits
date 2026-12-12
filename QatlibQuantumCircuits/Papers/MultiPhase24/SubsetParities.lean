module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import QatlibQuantumCircuits.Papers.SpiderNest21.ParityExpansion

/-! # Alternating subset parities for the multi-controlled phase

Staudacher, Schmid, Zeiher, Wille and Kranzlmüller, arXiv:2403.10864v2,
Theorem 1 and Appendix B.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MultiPhase24

open SpiderNest21
open scoped BigOperators

/-- The doubled parity sign difference, with alternating sign by support size, sums to
two to the arity on the all-one input and zero otherwise. -/
theorem alternating_parity_sum {V : Type*} (S : Finset V) (nonempty : S.Nonempty)
    (bits : V → Bool) :
    (∑ t ∈ S.powerset,
      (-1 : ℤ) ^ t.card * ((-1 : ℤ) ^ (t.filter (fun i => bits i = true)).card - 1)) =
        (2 : ℤ) ^ S.card * ∏ i ∈ S, bitValue (bits i) := by
  classical
  have constant : (∑ t ∈ S.powerset, (-1 : ℤ) ^ t.card) = 0 := by
    simp only [← Finset.prod_const]
    rw [← Finset.prod_one_add]
    simp [Finset.nonempty_iff_ne_empty.mp nonempty]
  have weighted :
      (∑ t ∈ S.powerset,
        (-1 : ℤ) ^ t.card * (-1 : ℤ) ^ (t.filter (fun i => bits i = true)).card) =
          (2 : ℤ) ^ S.card * ∏ i ∈ S, bitValue (bits i) := by
    calc
      _ = ∑ t ∈ S.powerset, ∏ i ∈ t, -(1 + (-2) * bitValue (bits i)) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← parity_sign_product, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        simp
      _ = ∏ i ∈ S, (1 + -(1 + (-2) * bitValue (bits i))) :=
        (Finset.prod_one_add S).symm
      _ = ∏ i ∈ S, 2 * bitValue (bits i) := by
        apply Finset.prod_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, weighted, constant, sub_zero]

end QatlibQuantumCircuits.MultiPhase24
