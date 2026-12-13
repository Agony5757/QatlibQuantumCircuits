module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! Complete ternary tree node count used to allocate physical qubits. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.TernaryMap20

/-- Number of nodes at strictly smaller depths than the given height. -/
def internalNodes (height : ℕ) : ℕ := ∑ level ∈ Finset.range height, 3 ^ level

/-- For every height, the sum of the internal levels satisfies the exact leaf-count equation. -/
theorem leaves_internal_nodes (height : ℕ) : 2 * internalNodes height + 1 = 3 ^ height := by
  induction height with
  | zero => simp [internalNodes]
  | succ height ih =>
    rw [internalNodes, Finset.sum_range_succ, ← internalNodes, pow_succ, ← ih]
    ring

/-- The full internal-node count equals the source's geometric closed form. -/
theorem internal_nodes_closed (height : ℕ) :
    internalNodes height = (3 ^ height - 1) / 2 := by
  rw [← leaves_internal_nodes]
  omega

end QatlibQuantumCircuits.TernaryMap20
