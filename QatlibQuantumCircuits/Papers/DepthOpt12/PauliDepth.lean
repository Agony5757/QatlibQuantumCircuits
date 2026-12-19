module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PairSearch
public import QatlibQuantumCircuits.Papers.DepthOpt12.PauliAndRoot

/-!
# Minimum ordinary depths in Figure 4

The three choices of bucket count make the upper and lower tables disjoint.
Reduction checks all entries, with the all-idle choice included.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check PairProbe

theorem x_depth : Minimum (matrix fig4a) 1 :=
  minimum (a:=0) (b:=0) (m:=1001) fig4a_checked (by decide +kernel) rfl

theorem y_depth : Minimum (control yGate) 3 := by
  rw [← fig4b_action]
  exact minimum (a:=1) (b:=1) (m:=1009) fig4b_checked (by decide +kernel) rfl

theorem z_depth : Minimum (control zGate) 3 := by
  rw [← fig4c_action]
  exact minimum (a:=1) (b:=1) (m:=1003) fig4c_checked (by decide +kernel) rfl

end QatlibQuantumCircuits.DepthOpt12.Figures
