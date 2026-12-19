module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Largest

/-!
# The five-wire data in Tables 1 and 2

Values in Table 1 are signed integers in units of one ten-thousandth
of a radian. Reported errors use the same decimal scale. Indexing is
numeric, independent of the order of the three printed column pairs.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.FiveWire

open Finset

abbrev I := Fin 32

def raw : I → ℤ :=
  ![27625,3161,-5961,-4804,3480,555,3844,-3860,
    -296,-1648,958,-3258,1719,-9482,-628,-3147,
    5047,409,1487,1174,-3464,175,2431,-1376,
    -1365,-478,2774,4631,-1144,-3891,752,-2298]

def mag (i : I) := (raw i).natAbs

def reported : I → ℕ :=
  ![9821,1574,2937,2379,1731,277,1910,1918,
    148,823,479,1622,859,4565,314,1567,
    2497,205,743,587,1723,87,1213,688,
    682,239,1383,2295,572,1933,376,1147]

set_option maxHeartbeats 800000 in
theorem table_one : ∀ i j : I, mag i < mag j ↔ reported i < reported j := by
  decide +kernel

theorem extremes : ∀ i : I, 175 ≤ mag i ∧ mag i ≤ 27625 ∧
    87 ≤ reported i ∧ reported i ≤ 9821 := by decide +kernel

def firstThree : Finset I := {21,8,17}
def firstFour := insert (25:I) firstThree
def nextFour := insert (5:I) firstThree
def firstFive := insert (5:I) firstFour
def high : Finset I := {0,13,2,16}

def total (A : Finset I) := ∑ i ∈ A, mag i ^ 2

theorem printed_energy :
    total firstFour = 514006 ∧ total nextFour = 593547 ∧
    firstFour.card = 4 ∧ nextFour.card = 4 := by decide +kernel

theorem high_check : high.card = 4 ∧ ∑ i ∈ high, mag i ≤ 50000 ∧
    ∀ i ∈ high, ∀ j : I, j ∉ high → mag j ≤ mag i := by decide +kernel

theorem alternate_fifth :
    ∀ i : I, i ∉ firstFive → 654750 ≤ total (insert i firstThree) := by decide +kernel

theorem missing_small : ∀ i ∈ firstThree,
    (firstFive.erase i).card = 4 ∧ 654750 ≤ total (firstFive.erase i) ∧
      ∀ x ∈ firstFive.erase i, ∀ y : I, y ≠ i → y ∉ firstFive.erase i → mag x ^ 2 ≤ mag y ^ 2 := by
  decide +kernel

end QatlibQuantumCircuits.ApproxDiag24.FiveWire
