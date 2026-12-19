module

public import QatlibQuantumCircuits.Papers.Hopps25.OLSQ
public import QatlibQuantumCircuits.Papers.Hopps25.Qiskit
public import QatlibQuantumCircuits.Papers.Hopps25.TwoQAN
public import QatlibQuantumCircuits.Papers.Hopps25.ArPhase

/-!
# Checks of specific prose comparisons

Equal weighting over available rows. The two censored HOPPS-CNOT rows
are skipped only in the columns where they have no value.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Benchmark

theorem olsq_peaks : Summary OLSQ.hoppsCountCount 500 253 ∧
    Summary OLSQ.hoppsCountDepth 571 303 ∧ Summary OLSQ.hoppsDepthCount 477 233 ∧
    Summary OLSQ.hoppsDepthDepth 571 391 :=
  ⟨OLSQ.hoppsCountCount_summary,OLSQ.hoppsCountDepth_summary,
    OLSQ.hoppsDepthCount_summary,OLSQ.hoppsDepthDepth_summary⟩

theorem peak_not_average :
    391 ≤ average OLSQ.hoppsDepthDepth ∧ average OLSQ.hoppsDepthDepth < 392 ∧
    average OLSQ.hoppsDepthDepth < 571 :=
  by decide +kernel

/-- Row 13 is rcadder6. Each pair gives the OLSQ baseline and the measured result. -/
theorem rcadder :
    OLSQ.cliffordCount[12]? = some (145,128) ∧ OLSQ.cliffordDepth[12]? = some (102,96) ∧
    OLSQ.hoppsCountCount[10]? = some (145,132) ∧ OLSQ.hoppsCountDepth[10]? = some (102,90) ∧
    OLSQ.hoppsDepthCount[12]? = some (145,132) ∧ OLSQ.hoppsDepthDepth[12]? = some (102,89) ∧
    saving (145,132) < saving (145,128) := by decide +kernel

theorem qiskit_labs :
    Qiskit.count5Depth[6]? = some (672,311) ∧ Qiskit.depth5Depth[6]? = some (672,318) ∧
    saving (672,311) = 45125/84 ∧ saving (672,318) = 7375/14 ∧
    424 < saving (672,318) ∧ saving (672,318) < saving (672,311) := by decide +kernel

theorem iterative_peaks : Summary Qiskit.count5Count 444 239 ∧
    Summary Qiskit.count5Depth 537 326 ∧ Summary Qiskit.depth5Depth 526 342 ∧
    Summary TwoQAN.count5Count 119 116 ∧ Summary TwoQAN.count5Depth 181 71 ∧
    Summary ArPhase.count5Count 66 33 ∧ Summary ArPhase.depth5Depth 90 28 :=
  ⟨Qiskit.count5Count_summary,Qiskit.count5Depth_summary,Qiskit.depth5Depth_summary,
    TwoQAN.count5Count_summary,TwoQAN.count5Depth_summary,
    ArPhase.count5Count_summary,ArPhase.depth5Depth_summary⟩

/-- The 2QAN MaxCut96 R4 entry trades a lower count for increased depth. -/
theorem opposite_change :
    TwoQAN.count5Count[3]? = some (2205,1962) ∧ TwoQAN.count5Depth[3]? = some (262,274) ∧
    0 < saving (2205,1962) ∧ saving (262,274) < 0 := by decide +kernel

end QatlibQuantumCircuits.Hopps25.Benchmark
