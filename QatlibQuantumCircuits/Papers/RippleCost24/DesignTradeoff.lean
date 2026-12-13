module

public import Mathlib.Data.Int.Basic

/-! # T-count and CNOT-depth crossovers of two ripple adders

arXiv:2401.17921v3, Table 1, §§3.1–3.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RippleCost24

/-- The reported T gate counts of the two designs. -/
def tCount31 (n : ℤ) : ℤ := 8 * n + 2
def tCount32 (n : ℤ) : ℤ := 11 * n - 8

/-- The corresponding reported CNOT depths. -/
def cxDepth31 (n : ℤ) : ℤ := 12 * n - 5
def cxDepth32 (n : ℤ) : ℤ := 10 * n - 3

/-- The first design uses fewer T gates at integer widths at least four. -/
theorem t_count_crossover (n : ℤ) : tCount31 n < tCount32 n ↔ 4 ≤ n := by
  unfold tCount31 tCount32
  omega

/-- At widths at least four the T improvement trades against greater CNOT depth. -/
theorem gate_depth_tradeoff (n : ℤ) (h : 4 ≤ n) :
    tCount31 n < tCount32 n ∧ cxDepth32 n < cxDepth31 n := by
  refine ⟨(t_count_crossover n).2 h, ?_⟩
  unfold cxDepth32 cxDepth31
  omega

end QatlibQuantumCircuits.RippleCost24
