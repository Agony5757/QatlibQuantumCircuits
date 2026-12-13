module

public import Mathlib.Data.Nat.Basic

/-! # Fat-Tree QRAM launch and local swap slots

arXiv:2502.06767v2, §4.3.1, Algorithm 1 and Fig. 6.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FatTree25

/-- Algorithm 1 starts query j in schedule slot 4j+1. -/
def launch (j : ℕ) : ℕ := 4 * j + 1

/-- Launch slots have exactly the required residue and the algorithm's
division recovers the starting query index. -/
theorem launch_decodes (j : ℕ) :
    launch j % 4 = 1 ∧ (launch j - 1) / 4 = j := by
  unfold launch
  omega

/-- A launch slot is assigned to at most one query. -/
theorem launch_injective : Function.Injective launch := by
  intro j k h
  unfold launch at h
  omega

/-- Distinct neighboring swap pairs with the same center parity use
disjoint nodes, both for SWAP-I and for SWAP-II. -/
theorem same_phase_pairs_disjoint (i j u : ℕ) (hPhase : i % 2 = j % 2) (hDistinct : i ≠ j) :
    (u = i ∨ u = i + 1) → ¬ (u = j ∨ u = j + 1) := by
  omega

end QatlibQuantumCircuits.FatTree25
