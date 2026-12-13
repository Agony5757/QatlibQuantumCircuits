module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

/-! # Boolean evaluation of polynomial addresses

arXiv:2408.16794v2, §2, Eqs. (4)–(5) and Lemma 1.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.PolyQram24

/-- The factor for one address bit, evaluated in the two-element field. -/
def addressFactor (b x : Bool) : ZMod 2 :=
  (if b then 0 else 1) + (if x then 1 else 0)

/-- The product of the source's bit factors on a Boolean input. -/
def addressEval {I : Type*} [Fintype I] (b x : I → Bool) : ZMod 2 :=
  ∏ i, addressFactor (b i) (x i)

/-- A Boolean input evaluates to a nonzero encoded address exactly at
the matching word, including the empty word. -/
theorem eval_selector {I : Type*} [Fintype I] (b x : I → Bool) :
    addressEval b x = if b = x then 1 else 0 := by
  classical
  have hBit (a d : Bool) : addressFactor a d = if a = d then 1 else 0 := by
    cases a <;> cases d <;> decide
  by_cases h : b = x
  · subst x
    simp [addressEval, hBit]
  · have hMismatch : ∃ i, b i ≠ x i := by
      by_contra! same
      exact h (funext same)
    obtain ⟨i, hi⟩ := hMismatch
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hBit, hi]

/-- Summing data-weighted encodings evaluates exactly to the entry at
the queried Boolean address. -/
theorem evaluate_table {I : Type*} [Fintype I] [DecidableEq I] (table : (I → Bool) → ZMod 2)
    (x : I → Bool) :
    (∑ b : I → Bool, table b * addressEval b x) = table x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [eval_selector]
  · intro b _ h
    simp [eval_selector, h]
  · simp

end QatlibQuantumCircuits.PolyQram24
