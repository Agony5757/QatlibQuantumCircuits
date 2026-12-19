module

public import QatlibQuantumCircuits.Papers.Hopps25.Reductions

/-!
# Table II, OLSQ reductions

Rows follow the printed order. Each pair gives the baseline and the output.
MaxCut8 E10, MaxCut7 E9, MaxCut6 E7, MaxCut5 E7, LABS4, LABS5, barencotof3, barencotof4,
barencotof5, mod54, modmult55, qft4, rcadder6, tof3, tof4, tof5, vbeadder3.
Only the two HOPPS-CNOT columns omit the first two rows marked out of limit.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Benchmark.OLSQ

def cnotPCount : List Reading :=
  [(26,26),(24,24),(14,14),(20,20),(8,8),(44,35),
   (44,38),(78,74),(110,108),(56,48),(131,115),(105,87),
   (145,139),(34,34),(61,61),(80,76),(86,79)]

theorem cnotPCount_summary : Summary cnotPCount 204 59 := by decide +kernel

def cnotPDepth : List Reading :=
  [(16,16),(18,18),(14,14),(13,13),(7,7),(35,28),
   (41,36),(70,65),(95,94),(49,40),(79,69),(101,82),
   (102,100),(33,31),(55,53),(71,68),(75,67)]

theorem cnotPDepth_summary : Summary cnotPDepth 200 68 := by decide +kernel

def cliffordCount : List Reading :=
  [(26,26),(24,24),(14,14),(20,20),(8,8),(44,35),
   (44,37),(78,69),(110,97),(56,39),(131,125),(105,80),
   (145,128),(34,34),(61,55),(80,69),(86,72)]

theorem cliffordCount_summary : Summary cliffordCount 303 100 := by decide +kernel

def cliffordDepth : List Reading :=
  [(16,16),(18,18),(14,14),(13,13),(7,7),(35,28),
   (41,32),(70,62),(95,79),(49,33),(79,75),(101,75),
   (102,96),(33,33),(55,52),(71,58),(75,55)]

theorem cliffordDepth_summary : Summary cliffordDepth 326 111 := by decide +kernel

def hoppsCountCount : List Reading :=
  [(14,14),(20,14),(8,6),(44,22),(44,28),(78,59),
   (110,88),(56,30),(131,106),(105,72),(145,132),(34,23),
   (61,53),(80,68),(86,62)]

theorem hoppsCountCount_summary : Summary hoppsCountCount 500 253 := by decide +kernel

theorem hoppsCountCount_mismatch : ¬ Summary hoppsCountCount 500 233 := by
  intro h
  exact (by decide : ¬ (500 = 500 ∧ 253 = 233)) (identifies hoppsCountCount_summary h)

def hoppsCountDepth : List Reading :=
  [(14,6),(13,11),(7,5),(35,21),(41,28),(70,49),
   (95,75),(49,28),(79,63),(101,69),(102,90),(33,19),
   (55,41),(71,61),(75,43)]

theorem hoppsCountDepth_summary : Summary hoppsCountDepth 571 303 := by decide +kernel

def hoppsDepthCount : List Reading :=
  [(26,19),(24,18),(14,14),(20,15),(8,6),(44,23),
   (44,29),(78,60),(110,89),(56,32),(131,110),(105,73),
   (145,132),(34,24),(61,55),(80,72),(86,66)]

theorem hoppsDepthCount_summary : Summary hoppsDepthCount 477 233 := by decide +kernel

theorem hoppsDepthCount_mismatch : ¬ Summary hoppsDepthCount 474 223 := by
  intro h
  exact (by decide : ¬ (477 = 474 ∧ 233 = 223)) (identifies hoppsDepthCount_summary h)

def hoppsDepthDepth : List Reading :=
  [(16,9),(18,8),(14,6),(13,8),(7,5),(35,15),
   (41,26),(70,45),(95,68),(49,24),(79,59),(101,60),
   (102,89),(33,17),(55,37),(71,53),(75,39)]

theorem hoppsDepthDepth_summary : Summary hoppsDepthDepth 571 391 := by decide +kernel

theorem hoppsDepthDepth_mismatch : ¬ Summary hoppsDepthDepth 571 399 := by
  intro h
  exact (by decide : ¬ (571 = 571 ∧ 391 = 399)) (identifies hoppsDepthDepth_summary h)

end QatlibQuantumCircuits.Hopps25.Benchmark.OLSQ
