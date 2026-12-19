module

public import QatlibQuantumCircuits.Papers.Hopps25.Reductions

/-!
# Table III, ArPhase reductions

Rows follow the printed order. Each pair gives the baseline and the output.
MaxCut16 R4, MaxCut32 R4, LABS20, LABS15, LABS10.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Benchmark.ArPhase

def bqsKitCount : List Reading :=
  [(463,461),(1949,1942),(7218,7210),(2229,2207),(363,360)]

theorem bqsKitCount_summary : Summary bqsKitCount 9 5 := by decide +kernel

def bqsKitDepth : List Reading :=
  [(274,273),(679,685),(2380,2384),(982,983),(220,216)]

theorem bqsKitDepth_summary : Summary bqsKitDepth 18 2 := by decide +kernel

def count3Count : List Reading :=
  [(463,461),(1949,1938),(7218,7211),(2229,2213),(363,360)]

theorem count3Count_summary : Summary count3Count 8 5 := by decide +kernel

def count3Depth : List Reading :=
  [(274,272),(679,678),(2380,2384),(982,988),(220,216)]

theorem count3Depth_summary : Summary count3Depth 18 3 := by decide +kernel

def depth3Count : List Reading :=
  [(463,461),(1949,1943),(7218,7211),(2229,2214),(363,360)]

theorem depth3Count_summary : Summary depth3Count 8 4 := by decide +kernel

def depth3Depth : List Reading :=
  [(274,272),(679,681),(2380,2383),(982,983),(220,217)]

theorem depth3Depth_summary : Summary depth3Depth 13 3 := by decide +kernel

def count5Count : List Reading :=
  [(463,448),(1949,1919),(7218,7107),(2229,2146),(363,339)]

theorem count5Count_summary : Summary count5Count 66 33 := by decide +kernel

def count5Depth : List Reading :=
  [(274,266),(679,680),(2380,2375),(982,977),(220,204)]

theorem count5Depth_summary : Summary count5Depth 72 21 := by decide +kernel

def depth5Count : List Reading :=
  [(463,450),(1949,1922),(7218,7130),(2229,2151),(363,342)]

theorem depth5Count_summary : Summary depth5Count 57 29 := by decide +kernel

def depth5Depth : List Reading :=
  [(274,264),(679,683),(2380,2359),(982,971),(220,200)]

theorem depth5Depth_summary : Summary depth5Depth 90 28 := by decide +kernel

theorem depth5Depth_mismatch : ¬ Summary depth5Depth 90 20 := by
  intro h
  exact (by decide : ¬ (90 = 90 ∧ 28 = 20)) (identifies depth5Depth_summary h)

end QatlibQuantumCircuits.Hopps25.Benchmark.ArPhase
