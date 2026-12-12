module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Compilation and execution time trade-off

Rosa et al., arXiv:2504.20291v2, §1, uses circuit depth as a proxy
for execution time and compares it with classical compilation time.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CompileTrade25

/-- End-to-end time in the depth-based latency model. -/
def time (compile latency depth : ℝ) : ℝ :=
  compile + latency * depth

/-- A shallower compiled circuit becomes preferable exactly when the
per-layer latency meets the threshold set by the compilation-time difference. -/
theorem shallower_time_iff (compileA compileB latency depthA depthB : ℝ)
    (shallower : depthA < depthB) :
    time compileA latency depthA ≤ time compileB latency depthB ↔
      (compileA - compileB) / (depthB - depthA) ≤ latency := by
  rw [div_le_iff₀ (sub_pos.mpr shallower)]
  unfold time
  constructor <;> intro h <;> nlinarith

end QatlibQuantumCircuits.CompileTrade25
