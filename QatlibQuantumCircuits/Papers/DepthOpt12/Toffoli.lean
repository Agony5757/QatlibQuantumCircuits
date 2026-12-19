module

public import QatlibQuantumCircuits.Papers.DepthOpt12.VerifyTable
public import QatlibQuantumCircuits.Papers.DepthOpt12.ThreeDiagrams

/-!
# Toffoli at total depth eight and T-depth three

Both diagrams are verified against the same three-bit permutation on every
complex matrix entry. The depth-eight circuit uses six CNOTs, while the
three-stage circuit uses seven. The two bounds have separate witnesses.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check Hardware Qatlib.Foundations.PureStateMath

/-- Top and middle control the low bit in diagram order. -/
def toffoli (x : Reg 3) := Function.update x 2 (x 2 ^^ (x 0 && x 1))

theorem toffoli_involution : Function.Involutive toffoli := by
  intro x
  simp [toffoli]

theorem toffoli_three : classicalMap fig13 total toffoli :=
  check_classical (by decide +kernel)

theorem toffoli_eight : classicalMap fig7a total toffoli :=
  check_classical (by decide +kernel)

theorem toffoli_equal : matrix fig13 = matrix fig7a := by
  ext i j
  exact (toffoli_three j i rfl).trans (toffoli_eight j i rfl).symm

theorem toffoli_amplitudes (ψ : QState (Reg 3)) (x : Reg 3) :
    ApplyGate (matrix fig13) ψ x = ψ (toffoli x) :=
  toffoli_three.involution toffoli_involution ψ x

/-- The comparison in the abstract is about the stage count. -/
theorem stage_saving : 100 * (5 - tdepth fig13.phases) = 40 * 5 := by
  rw [fig13_checked.phaseDepth]

end QatlibQuantumCircuits.DepthOpt12.Figures
