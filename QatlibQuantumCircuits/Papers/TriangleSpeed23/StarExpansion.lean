module

public import QatlibQuantumCircuits.Papers.NearOptimal18.HadamardEuler
public import QatlibQuantumCircuits.Papers.TriangleZx19.TriangleComposition

/-! # The star edge and its two matrix summands

Koch, Yeung and Wang, arXiv:2307.01803v1, §3.1, rule (S), and §3.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TriangleSpeed23

open scoped Matrix

/-- The symmetric star edge of the source. -/
def starEdge : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 0]

/-- The star is the upper-triangular generator composed with the bit flip. -/
theorem star_from_triangle :
    starEdge = TriangleZx19.triangle (1 : ℂ) * !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starEdge, TriangleZx19.triangle, Matrix.mul_apply, Fin.sum_univ_two]

/-- The star admits a two-term expansion into the unnormalized Hadamard and the
projector onto the one label. -/
theorem star_two_terms :
    starEdge = NearOptimal18.walsh + !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [starEdge, NearOptimal18.walsh]

end QatlibQuantumCircuits.TriangleSpeed23
