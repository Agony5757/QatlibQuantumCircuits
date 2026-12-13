module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.NormNum

/-! # Sequential and parallel bucket-brigade depth formulas

arXiv:2002.09340v2, Fig. 3 and Eq. (3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParallelQuery20

/-- Comparison depth for the sequential circuit. -/
def sequentialDepth (q : ℕ) : ℕ := 21 * 2 ^ q + 2 * q - 26

/-- The sum of the fanout, query, and fanin depths. -/
def parallelDepth (q : ℕ) : ℕ := 10 * q + 10 + 4 * q

/-- The reported parallel depth has exactly the claimed linear form. -/
theorem parallel_depth_linear (q : ℕ) : parallelDepth q = 14 * q + 10 := by
  unfold parallelDepth
  omega

/-- At each width of at least two the given parallel expression is
strictly smaller than the sequential one. -/
theorem parallel_depth_lt (q : ℕ) (hq : 2 ≤ q) : parallelDepth q < sequentialDepth q := by
  have hPow (n : ℕ) (hn : 0 < n) : 2 * n ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ k =>
        have hp := ih (Nat.zero_lt_succ k)
        rw [Nat.pow_succ]
        omega
  have hLower := hPow q (by omega)
  rw [parallel_depth_linear]
  unfold sequentialDepth
  omega

end QatlibQuantumCircuits.ParallelQuery20
