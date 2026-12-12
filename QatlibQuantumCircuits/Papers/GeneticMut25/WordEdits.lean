module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Length and circuit effects of local word mutations

Kölle et al., arXiv:2504.06413v1, §3.7, Figures 4–7,
and §3.9. Circuit words are evaluated in multiplication order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GeneticMut25

/-- The source's one-gate change, insertion and deletion moves respectively
preserve, increase and decrease the number of gates by the stated amounts. -/
theorem edit_lengths {G : Type*} (front back : List G) (old new : G) :
    (front ++ [new] ++ back).length = (front ++ [old] ++ back).length ∧
    (front ++ [old, new] ++ back).length = (front ++ [old] ++ back).length + 1 ∧
    (front ++ [old] ++ back).length = (front ++ back).length + 1 := by
  refine ⟨by simp, ?_, ?_⟩
  all_goals
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Swapping two adjacent commuting gates keeps the product of the whole word unchanged. -/
theorem swap_commuting {G : Type*} [Monoid G] (front back : List G) {a b : G}
    (commutes : a * b = b * a) :
    (front ++ [a, b] ++ back).prod = (front ++ [b, a] ++ back).prod := by
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, commutes]

end QatlibQuantumCircuits.GeneticMut25
