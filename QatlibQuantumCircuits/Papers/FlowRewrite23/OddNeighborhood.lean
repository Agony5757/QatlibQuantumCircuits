module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Binary linearity of the odd-neighborhood operator

McElvanney and Backens, arXiv:2304.08166v2, Definition 2.4 and the
support changes used in vertex splitting.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FlowRewrite23

open scoped BigOperators

/-- The odd-neighborhood bit for a support vector at a vertex. -/
noncomputable def oddBit {V : Type*} [Fintype V] (G : SimpleGraph V)
    (support : V → ZMod 2) (v : V) : ZMod 2 := by
  classical
  exact ∑ w, if G.Adj v w then support w else 0

/-- Adding two support vectors adds their odd-neighborhood vectors. -/
theorem odd_bit_add {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V → ZMod 2) (v : V) :
    oddBit G (a + b) v = oddBit G a v + oddBit G b v := by
  classical
  simp only [oddBit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : G.Adj v w <;> simp [h]

/-- Repeated support cancels the corresponding odd-neighborhood bit. -/
theorem odd_bit_double {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ZMod 2) (v : V) :
    oddBit G (a + a) v = 0 := by
  rw [odd_bit_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

end QatlibQuantumCircuits.FlowRewrite23
