module

import QatlibQuantumCircuits.Papers.BucketQram25.LookupBasis
import QatlibQuantumCircuits.Papers.CoherRouter25.AddressBranches
import QatlibQuantumCircuits.Papers.FatTree25.PipelineSlots
import QatlibQuantumCircuits.Papers.MbqcCla09.CarryNetworks
import QatlibQuantumCircuits.Papers.MbqcResources09.DepthFormula
import QatlibQuantumCircuits.Papers.OutplaceMbqc09.ReversibleSum
import QatlibQuantumCircuits.Papers.QramRepair23.BinomialYield
import QatlibQuantumCircuits.Papers.RadixCla23.CarryGroups

open QatlibQuantumCircuits

example {A : Type} (table : A → Bool) (i : A) (a : ℂ) :
    BucketQram25.lookup table (Finsupp.single (i, false) a) =
      Finsupp.single (i, table i) a :=
  BucketQram25.lookup_basis table i a

example (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      (Bool.xor (Bool.xor a b) c).toNat + 2 * ((MbqcCla09.Carry.bit a b).apply c).toNat :=
  MbqcCla09.bit_sum a b c

example {A : Type} (address : Fin 3) (v : A × A × A) :
    CoherRouter25.route address (CoherRouter25.route address v) = v :=
  CoherRouter25.route_involutive address v

example (i : ℕ) : FatTree25.launch i % 4 = 1 :=
  (FatTree25.launch_decodes i).1

example (width : ℕ) : MbqcResources09.measurementDepth width ≤ 4 * Nat.log 2 width + 14 :=
  MbqcResources09.measurement_depth_le width

example {G : Type} [AddGroup G] (a b : G) :
    OutplaceMbqc09.addIntoTarget (a, b, 0) = (a, b, a + b) :=
  OutplaceMbqc09.zero_target a b

example (n k : ℕ) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    QramRepair23.repairYield n k p ≤ QramRepair23.repairYield n (k + 1) p :=
  QramRepair23.yield_nondecreasing n k p h₀ h₁

example (blocks : List (List MbqcCla09.Carry)) :
    RadixCla23.summarize blocks.flatten = RadixCla23.summarize (blocks.map RadixCla23.summarize) :=
  RadixCla23.summarize_groups blocks

example (high low : MbqcCla09.Carry) (h : (high.gen && high.prop) = false) :
    high.apply true = Bool.xor high.gen (high.prop && true) :=
  (MbqcCla09.xor_forms high low true h).1
