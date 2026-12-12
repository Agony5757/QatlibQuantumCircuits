module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! # Quarter turns and Pauli frames for single-qubit pulses

Ryan, Laforest and Laflamme, arXiv:0808.3973v1, Eq. (8) and Figure 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NmrRb08

/-- A positive quarter-turn about one of the three Cartesian axes of the Bloch vector. -/
def quarter (axis : Fin 3) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if axis = 0 then ![v 0, -v 2, v 1]
  else if axis = 1 then ![v 2, v 1, -v 0]
  else ![-v 1, v 0, v 2]

/-- Each Pauli-frame update fixes its axis and reverses the other two coordinates. -/
def pauliFrame (axis : Fin 3) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = axis then v i else -v i

/-- Doubling a quarter-turn produces the corresponding Pauli frame update. -/
theorem quarter_twice (axis : Fin 3) (v : Fin 3 → ℝ) :
    quarter axis (quarter axis v) = pauliFrame axis v := by
  funext i
  fin_cases axis <;> fin_cases i <;> simp [quarter, pauliFrame]

/-- The update is an involution, hence the four same quarter-turns restore every vector. -/
theorem quarter_four_times (axis : Fin 3) (v : Fin 3 → ℝ) :
    quarter axis (quarter axis (quarter axis (quarter axis v))) = v := by
  rw [quarter_twice, quarter_twice]
  funext i
  by_cases h : i = axis <;> simp [pauliFrame, h]

end QatlibQuantumCircuits.NmrRb08
