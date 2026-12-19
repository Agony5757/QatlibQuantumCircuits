module

public import QatlibQuantumCircuits.Papers.Hopps25.Reductions

/-!
# Table III, TwoQAN reductions

Rows follow the printed order. Each pair gives the baseline and the output.
MaxCut16 R4, MaxCut32 R4, MaxCut64 R4, MaxCut96 R4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Benchmark.TwoQAN

def bqsKitCount : List Reading :=
  [(168,159),(437,411),(1169,1103),(2205,2083)]

theorem bqsKitCount_summary : Summary bqsKitCount 59 56 := by decide +kernel

def bqsKitDepth : List Reading :=
  [(68,64),(97,97),(209,208),(262,262)]

theorem bqsKitDepth_summary : Summary bqsKitDepth 58 15 := by decide +kernel

def count3Count : List Reading :=
  [(168,158),(437,403),(1169,1097),(2205,2078)]

theorem count3Count_summary : Summary count3Count 77 64 := by decide +kernel

def count3Depth : List Reading :=
  [(68,63),(97,93),(209,205),(262,258)]

theorem count3Depth_summary : Summary count3Depth 73 37 := by decide +kernel

def depth3Count : List Reading :=
  [(168,157),(437,403),(1169,1108),(2205,2063)]

theorem depth3Count_summary : Summary depth3Count 77 64 := by decide +kernel

def depth3Depth : List Reading :=
  [(68,65),(97,96),(209,201),(262,254)]

theorem depth3Depth_summary : Summary depth3Depth 44 30 := by decide +kernel

def count5Count : List Reading :=
  [(168,148),(437,385),(1169,1031),(2205,1962)]

theorem count5Count_summary : Summary count5Count 119 116 := by decide +kernel

def count5Depth : List Reading :=
  [(68,60),(97,94),(209,171),(262,274)]

theorem count5Depth_summary : Summary count5Depth 181 71 := by decide +kernel

def depth5Count : List Reading :=
  [(168,152),(437,387),(1169,1041),(2205,1952)]

theorem depth5Count_summary : Summary depth5Count 114 108 := by decide +kernel

def depth5Depth : List Reading :=
  [(68,71),(97,91),(209,184),(262,239)]

theorem depth5Depth_summary : Summary depth5Depth 119 56 := by decide +kernel

end QatlibQuantumCircuits.Hopps25.Benchmark.TwoQAN
