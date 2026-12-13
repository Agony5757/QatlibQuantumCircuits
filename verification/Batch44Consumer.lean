module

import QatlibQuantumCircuits.Papers.ApproxQram22.HammingAccounting
import QatlibQuantumCircuits.Papers.BucketNoise15.PathProbabilities
import QatlibQuantumCircuits.Papers.CircuitDb19.PostselectionMass
import QatlibQuantumCircuits.Papers.DraperCla04.WordArithmetic
import QatlibQuantumCircuits.Papers.ExtendedQram24.DelayedXFrame
import QatlibQuantumCircuits.Papers.FanoutAdder09.BasisFanout
import QatlibQuantumCircuits.Papers.FaultyTowers24.FlagMask
import QatlibQuantumCircuits.Papers.NativeQram23.SwapPhases

open QatlibQuantumCircuits
open scoped BigOperators

example {S I : Type} [Fintype S] [Fintype I] (prediction actual : S → I → Bool) :
    (∑ s, if hammingDist (prediction s) (actual s) = 0 then 0 else 1) ≤
      ∑ s, hammingDist (prediction s) (actual s) :=
  ApproxQram22.incorrect_count_le prediction actual

example (s : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range n, s ^ k) - (∏ k ∈ Finset.range (n + 1), s ^ k) =
      s ^ (n * (n - 1) / 2) * (1 - s ^ n) :=
  BucketNoise15.wrong_path_factor s n

example {I : Type} [Fintype I] (weight angle : I → ℝ) :
    CircuitDb19.successMass weight angle + CircuitDb19.failureMass weight angle = ∑ i, weight i :=
  CircuitDb19.branch_mass_sum weight angle

example (columns : List (Bool × Bool)) (cin : Bool) :
    DraperCla04.sumValue columns cin =
      DraperCla04.laneValue Prod.fst columns + DraperCla04.laneValue Prod.snd columns + cin.toNat :=
  DraperCla04.sum_word_exact columns cin

example (c initial : Bool) (data : Bool × Bool) :
    ExtendedQram24.route c (ExtendedQram24.flipAt initial data) =
      ExtendedQram24.flipAt (Bool.xor initial c) (ExtendedQram24.route c data) :=
  ExtendedQram24.route_x_frame c initial data

example {I : Type} (b : Bool) :
    FanoutAdder09.fanout (b, fun _ : I => false) = (b, fun _ : I => b) :=
  FanoutAdder09.clean_fanout b

example {I : Type} (tested : Finset I) (mask input expected : I → Bool)
    (h : ∀ k ∈ tested, mask k = false) :
    let flag := decide (∀ k ∈ tested, input k = expected k)
    let changed := FaultyTowers24.flipMasked mask flag input
    Bool.xor flag (decide (∀ k ∈ tested, changed k = expected k)) = false :=
  FaultyTowers24.flag_cleanup tested mask input expected h

example (a b : Bool) :
    NativeQram23.nativePhase a b * (NativeQram23.adjointS b * NativeQram23.adjointS a) = 1 :=
  NativeQram23.correct_after a b
