module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PairSearch
public import QatlibQuantumCircuits.Papers.DepthOpt12.PauliAndRoot

/-!
# Minimum ordinary depths of the two controlled phase rotations

Each radius-two table includes all 38² descriptions, with the empty padded
choice available. The computations are reductions of closed propositions.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open PairProbe ExactCT14.CT

set_option maxHeartbeats 3200000 in
theorem p_depth : Minimum (control S) 4 := by
  rw [← fig5b_action]
  exact minimum (a:=1) (b:=2) (m:=3033) fig5b_checked (by decide +kernel) rfl

set_option maxHeartbeats 5000000 in
theorem root_depth : Minimum (control rootX) 5 := by
  rw [← fig5c_action]
  exact minimum (a:=2) (b:=2) (m:=20931) fig5c_checked (by decide +kernel) rfl

end QatlibQuantumCircuits.DepthOpt12.Figures
