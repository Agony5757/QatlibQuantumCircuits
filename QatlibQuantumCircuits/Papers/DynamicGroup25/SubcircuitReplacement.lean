module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Count

/-! # Fixed-block replacement in grouped circuit optimization

Chen, Liu, Xu, Li, Li and He, arXiv:2507.14434v1, §§3.3.1–3.3.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DynamicGroup25

/-- Multiplicative interpretation of gates listed in execution order. -/
def run {Gate Sem : Type*} [Monoid Sem] (gateMap : Gate → Sem) (gates : List Gate) : Sem :=
  (gates.reverse.map gateMap).prod

/-- Substituting an equivalent subcircuit preserves the interpretation with any fixed
prefix and suffix. -/
theorem replace_preserves_run {Gate Sem : Type*} [Monoid Sem] (gateMap : Gate → Sem)
    (before old new after : List Gate) (same : run gateMap new = run gateMap old) :
    run gateMap (before ++ new ++ after) = run gateMap (before ++ old ++ after) := by
  simp only [run, List.reverse_append, List.map_append, List.prod_append] at same ⊢
  rw [same]

/-- If the substitute has no more counted gates, neither does the surrounding concatenation. -/
theorem replace_count_nonincreasing {Gate : Type*} (twoQubit : Gate → Bool)
    (before old new after : List Gate) (count : new.countP twoQubit ≤ old.countP twoQubit) :
    (before ++ new ++ after).countP twoQubit ≤ (before ++ old ++ after).countP twoQubit := by
  simp only [List.countP_append]
  omega

end QatlibQuantumCircuits.DynamicGroup25
