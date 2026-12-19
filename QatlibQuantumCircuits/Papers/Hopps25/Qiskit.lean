module

public import QatlibQuantumCircuits.Papers.Hopps25.Reductions

/-!
# Table III, Qiskit reductions

Rows follow the printed order. Each pair gives the baseline and the output.
MaxCut16 R4, MaxCut32 R4, MaxCut64 R4, MaxCut96 R4, LABS20, LABS15, LABS10.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Benchmark.Qiskit

def bqsKitCount : List Reading :=
  [(137,127),(392,389),(1358,1285),(2649,2386),(12585,10183),(4128,3234),
   (875,663)]

theorem bqsKitCount_summary : Summary bqsKitCount 242 126 := by decide +kernel

def bqsKitDepth : List Reading :=
  [(79,74),(193,183),(561,549),(1086,891),(7459,5826),(2808,2176),
   (672,513)]

theorem bqsKitDepth_summary : Summary bqsKitDepth 236 142 := by decide +kernel

def count3Count : List Reading :=
  [(137,119),(392,375),(1358,1286),(2649,2378),(12585,10079),(4128,3171),
   (875,637)]

theorem count3Count_summary : Summary count3Count 272 147 := by decide +kernel

def count3Depth : List Reading :=
  [(79,74),(193,185),(561,528),(1086,902),(7459,5683),(2808,2085),
   (672,470)]

theorem count3Depth_summary : Summary count3Depth 300 161 := by decide +kernel

theorem count3Depth_mismatch : ¬ Summary count3Depth 300 160 := by
  intro h
  exact (by decide : ¬ (300 = 300 ∧ 161 = 160)) (identifies count3Depth_summary h)

def depth3Count : List Reading :=
  [(137,121),(392,372),(1358,1267),(2649,2385),(12585,10041),(4128,3196),
   (875,641)]

theorem depth3Count_summary : Summary depth3Count 267 147 := by decide +kernel

def depth3Depth : List Reading :=
  [(79,73),(193,177),(561,537),(1086,878),(7459,5629),(2808,2112),
   (672,473)]

theorem depth3Depth_summary : Summary depth3Depth 296 168 := by decide +kernel

def count5Count : List Reading :=
  [(137,111),(392,354),(1358,1185),(2649,2316),(12585,8522),(4128,2594),
   (875,486)]

theorem count5Count_summary : Summary count5Count 444 239 := by decide +kernel

def count5Depth : List Reading :=
  [(79,60),(193,159),(561,465),(1086,800),(7459,4245),(2808,1490),
   (672,311)]

theorem count5Depth_summary : Summary count5Depth 537 326 := by decide +kernel

theorem count5Depth_mismatch : ¬ Summary count5Depth 421 230 := by
  intro h
  exact (by decide : ¬ (537 = 421 ∧ 326 = 230)) (identifies count5Depth_summary h)

def depth5Count : List Reading :=
  [(137,117),(392,354),(1358,1214),(2649,2288),(12585,8323),(4128,2608),
   (875,506)]

theorem depth5Count_summary : Summary depth5Count 421 230 := by decide +kernel

theorem depth5Count_mismatch : ¬ Summary depth5Count 375 192 := by
  intro h
  exact (by decide : ¬ (421 = 375 ∧ 230 = 192)) (identifies depth5Count_summary h)

def depth5Depth : List Reading :=
  [(79,62),(193,146),(561,467),(1086,745),(7459,4057),(2808,1469),
   (672,318)]

theorem depth5Depth_summary : Summary depth5Depth 526 342 := by decide +kernel

theorem depth5Depth_mismatch : ¬ Summary depth5Depth 424 221 := by
  intro h
  exact (by decide : ¬ (526 = 424 ∧ 342 = 221)) (identifies depth5Depth_summary h)

end QatlibQuantumCircuits.Hopps25.Benchmark.Qiskit
