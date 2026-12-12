module

public import Mathlib.Analysis.Complex.Basic

/-! # Weighted paths in the decision diagram of a Bell state

Wille, Burgholzer, Hillmich, Grurl, Ploier and Peham, arXiv:2301.04147v1,
§III and Figure 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DesignTools23

/-- Evaluate a two-level weighted path with a scalar root edge. -/
def pathValue (root : ℂ) (first : Bool → ℂ) (second : Bool → Bool → ℂ) (a b : Bool) : ℂ :=
  root * first a * second a b

/-- A common scalar can be kept on the root edge without changing the componentwise
amplitude formula. -/
theorem root_weight_scales (root common : ℂ) (first : Bool → ℂ) (second : Bool → Bool → ℂ)
    (a b : Bool) :
    pathValue (common * root) first second a b = common * pathValue root first second a b := by
  simp [pathValue, mul_assoc]

/-- The Bell diagram in Figure 1 yields exactly the two nonzero array entries. -/
theorem bell_path_values (root : ℂ) (a b : Bool) :
    pathValue root (fun _ => 1) (fun x y => if x = y then 1 else 0) a b =
      if a = b then root else 0 := by
  by_cases h : a = b <;> simp [pathValue, h]

end QatlibQuantumCircuits.DesignTools23
