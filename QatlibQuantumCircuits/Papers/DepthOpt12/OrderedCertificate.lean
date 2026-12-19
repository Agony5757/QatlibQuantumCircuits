module

public import QatlibQuantumCircuits.Papers.DepthOpt12.OrderedCost
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-!
# A single ordered-search certificate and its boundary cases

The geometrical estimate used in the original runtime proof fails even with
three choices and half-depth three. The replacement bound needs b ≥ 2.
The identity alphabet makes the logarithm vanish.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Ordered

/-- The three terms are 3, 9 and 27. The claimed expression is less than 29.
Even putting the subtraction in the exponent would not give an upper bound. -/
theorem geometric_failure :
    (3^3 : ℚ) * (1 + 1/(3^3-1)) < 3 + 3^2 + 3^3 ∧
    (3^3 : ℚ) * (1 + 1/3^(3-1:ℕ)) < 3 + 3^2 + 3^3 := by norm_num

variable {G : Type*} [Group G] [LinearOrder G]

/-- At b = 1 the claimed complexity expression is identically zero, whereas
even checking the empty word costs a positive number of operations. -/
theorem singleton_boundary (g U : G) (cap : ℕ) :
    size [g].length cap * Nat.log 2 (size [g].length cap) = 0 ∧ 0 < (scan [g] U cap).2 := by
  refine ⟨by simp [size],?_⟩
  cases cap with
  | zero =>
    change 0 < (probe [g] U 0).2
    exact Nat.zero_lt_succ _
  | succ n =>
    rw [scan]
    cases (scan [g] U n).1 <;> exact Nat.zero_lt_succ _

variable {A W : Type*} [Fintype A]

/-- One sorted scan, with the search work, maximum table exponent and primitive
critical-path property certified together. -/
theorem certified_scan (D : Device A W G) (U : G) (L : ℕ) (hl : 1 ≤ L)
    (hb : 2 ≤ D.catalogue.length) :
    let ans := scan D.catalogue U L
    let N := size D.catalogue.length L
    ans.2 ≤ 192*N*Nat.log 2 N ∧
    (∀ d ≤ L, d/2 ≤ half L ∧ d-d/2 ≤ half L) ∧
    (ans.1 = none ↔ ¬ ∃ v, D.Depth v L ∧ D.value v = U) ∧
    ∀ w, ans.1 = some w → ∃ ls : List (List A), ls.map D.value = w ∧
      (∀ u ∈ ls, D.Layer u) ∧ D.value ls.flatten = U ∧ D.Depth ls.flatten w.length ∧
      w.length ≤ L ∧ ∀ v d, D.Depth v d → D.value v = U → w.length ≤ d := by
  refine ⟨scan_cost hb U L hl,fun _ hd => half_table_bound hd,?_,
    fun _ e => D.realize_optimum D.catalogue_ok (scan_optimal e)⟩
  rw [scan_none,D.feasible_iff D.catalogue_ok]
  simp

end QatlibQuantumCircuits.DepthOpt12.Ordered
