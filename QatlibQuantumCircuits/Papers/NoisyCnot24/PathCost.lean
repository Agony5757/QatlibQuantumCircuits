module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-! # Multiplicative surrogate cost of serial noisy CNOT gates

Kim et al., arXiv:2405.19891v1, §3.3, Definition 3.3, and §4,
Lemma 4.1 and Eqs. (26)–(30). Edge factors are the scaled survival factors.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NoisyCnot24

/-- The serial cost for a word of error rates under the paper's scaling factor `α`. -/
def pathCost (α : ℝ) (rates : List ℝ) : ℝ :=
  1 - (rates.map fun p => 1 - α * p).prod

/-- Adding a common final edge with a nonnegative survival factor preserves cost ordering. -/
theorem extend_cost_le {α q : ℝ} {rates other : List ℝ}
    (survives : 0 ≤ 1 - α * q) (cheaper : pathCost α rates ≤ pathCost α other) :
    pathCost α (rates ++ [q]) ≤ pathCost α (other ++ [q]) := by
  simp only [pathCost, sub_le_sub_iff_left] at cheaper
  simpa [pathCost, List.map_append, List.prod_append] using
    (sub_le_sub_left (mul_le_mul_of_nonneg_right cheaper survives) (1 : ℝ))

/-- The two comparisons in the crossing argument are contradictory if both prefixes
have positive survival factors and the common edge strictly decreases survival. -/
theorem no_opposite_crossing {α q : ℝ} {a b : List ℝ}
    (ha : 0 < (a.map fun p => 1 - α * p).prod)
    (hb : 0 < (b.map fun p => 1 - α * p).prod) (hq : 0 < α * q) :
    ¬ (pathCost α (a ++ [q]) ≤ pathCost α b ∧
       pathCost α (b ++ [q]) ≤ pathCost α a) := by
  intro h
  simp only [pathCost, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, sub_le_sub_iff_left] at h
  have ha' := mul_lt_mul_of_pos_left (show 1 - α * q < 1 by linarith) ha
  have hb' := mul_lt_mul_of_pos_left (show 1 - α * q < 1 by linarith) hb
  linarith [h.1, h.2]

end QatlibQuantumCircuits.NoisyCnot24
