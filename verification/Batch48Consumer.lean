module

import QatlibQuantumCircuits.Papers.AdaptiveQrom20.BoundAggregation
import QatlibQuantumCircuits.Papers.BandedAdder23.PhaseTail
import QatlibQuantumCircuits.Papers.DirectedWalk22.ResetChirality
import QatlibQuantumCircuits.Papers.GridAdder10.InterleavedLayout
import QatlibQuantumCircuits.Papers.ModularMul18.BarrettCorrection
import QatlibQuantumCircuits.Papers.RippleCost24.DesignTradeoff
import QatlibQuantumCircuits.Papers.StateTransfer16.PolarizationPopulations
import QatlibQuantumCircuits.Papers.VentAdder25.CarryPhase

open QatlibQuantumCircuits
open scoped BigOperators

example {I : Type} (rs : Finset I) (x : I → ℝ) (cap : ℝ)
    (h₀ : ∀ i ∈ rs, 0 ≤ x i) (h₁ : ∀ i ∈ rs, x i ≤ cap) (hc : cap ≤ 1) :
    (∑ i ∈ rs, (Real.sqrt (x i) + x i / 2)) ≤
      (rs.card : ℝ) * ((3 / 2) * Real.sqrt cap) :=
  AdaptiveQrom20.aggregate_bound rs x cap h₀ h₁ hc

example (r : ℝ) (b n : ℕ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    BandedAdder23.tailWeights r b n ≤ r ^ (b + 1) / (1 - r) :=
  BandedAdder23.tail_le r b n h₀ h₁

example {I : Type} (old next : Bool) :
    DirectedWalk22.reencode old next (fun _ : I => old) = (next, fun _ : I => next) :=
  DirectedWalk22.common_chirality old next

example (height i : ℕ) :
    GridAdder10.physicalRow height i true = GridAdder10.physicalRow height i false + 1 :=
  GridAdder10.paired_rows height i

example (modulus product approx : ℤ) (h₀ : 0 ≤ product - approx * modulus)
    (h₁ : product - approx * modulus < 2 * modulus) :
    ModularMul18.correctOnce modulus (product - approx * modulus) = product % modulus :=
  ModularMul18.corrected_product modulus product approx h₀ h₁

example (n : ℤ) (h : 4 ≤ n) :
    RippleCost24.tCount31 n < RippleCost24.tCount32 n ∧
      RippleCost24.cxDepth32 n < RippleCost24.cxDepth31 n :=
  RippleCost24.gate_depth_tradeoff n h

example (p v h k : ℝ) :
    (StateTransfer16.diagonal p v h k).2.1 - (StateTransfer16.diagonal p v h k).2.2 =
      (1 - p) * (h - k) :=
  StateTransfer16.contrast_attenuation p v h k

example (c t : Bool) :
    (Bool.xor (Bool.xor t c) c, VentAdder25.signBit t * VentAdder25.signBit (Bool.xor t c)) =
      (t, VentAdder25.signBit c) :=
  VentAdder25.carry_phase_kickback c t
