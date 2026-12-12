module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Order.Bounds.Defs

/-! # Minimum exact suffix length

Theißinger, Gerlach, Berghaus and Bauckhage, arXiv:2602.15146v2, §4, Eq. (2).
The group law is the paper's matrix product, with the prefix on the left.
-/

@[expose] public section

namespace QatlibQuantumCircuits.BeamSynth26

/-- The ordered product of a word of gates in the given library. -/
def evaluate {Gate G : Type*} [Monoid G] (gate : Gate → G) (word : List Gate) : G :=
  (word.map gate).prod

/-- With a fixed prefix, a suffix finishes the target exactly when it realizes
the residual in Eq. (2). -/
theorem completes_iff {Gate G : Type*} [Group G] (gate : Gate → G)
    (initial suffix : List Gate) (target : G) :
    evaluate gate (initial ++ suffix) = target ↔
      evaluate gate suffix = (evaluate gate initial)⁻¹ * target := by
  simp only [evaluate, List.map_append, List.prod_append]
  exact eq_inv_mul_iff_mul_eq.symm

/-- Minimizing the number of gates in an exact continuation is equivalent to
minimizing the number of gates realizing the residual. -/
theorem leastSuffix_iff {Gate G : Type*} [Group G] (gate : Gate → G)
    (initial : List Gate) (target : G) (steps : ℕ) :
    IsLeast {n : ℕ | ∃ suffix, suffix.length = n ∧ evaluate gate (initial ++ suffix) = target}
        steps ↔
      IsLeast {n : ℕ | ∃ suffix, suffix.length = n ∧
          evaluate gate suffix = (evaluate gate initial)⁻¹ * target} steps := by
  simp only [completes_iff]

end QatlibQuantumCircuits.BeamSynth26
