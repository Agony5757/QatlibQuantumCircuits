module

import QatlibQuantumCircuits.Papers.AdderAutoenc18.RetainedDecode
import QatlibQuantumCircuits.Papers.BucketPrepare20.ProbabilitySplit
import QatlibQuantumCircuits.Papers.CausalQram23.OutsideCone
import QatlibQuantumCircuits.Papers.ContQram20.LoadingRotation
import QatlibQuantumCircuits.Papers.ParallelQuery20.DepthComparison
import QatlibQuantumCircuits.Papers.QromPredecode22.AddressGroups
import QatlibQuantumCircuits.Papers.RobustMemory12.UniformFlips
import QatlibQuantumCircuits.Papers.RydbergMemory13.PopulationBalance

open QatlibQuantumCircuits
open scoped BigOperators

example {K V W : Type} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) (x : V) :
    AdderAutoenc18.decodeAfter e LinearMap.id x = x :=
  AdderAutoenc18.decode_identity e x

example (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (h : 0 < l + r) :
    (Real.sqrt (l + r) * Real.sqrt (l / (l + r))) ^ 2 = l :=
  (BucketPrepare20.child_probability_split l r hl hr h).1

example (s d v x t m : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (h : v * |t| + m ≤ x) :
    CausalQram23.envelope s d v x t ≤ s * Real.exp (-d * m) :=
  CausalQram23.outside_cone_bound s d v x t m hs hd h

example (q a b : ℝ) (h : 1 ≤ q) :
    (ContQram20.rotate q a b).1 ^ 2 + (ContQram20.rotate q a b).2 ^ 2 =
      a ^ 2 + b ^ 2 :=
  ContQram20.rotation_preserves_mass q a b h

example (q : ℕ) (h : 2 ≤ q) :
    ParallelQuery20.parallelDepth q < ParallelQuery20.sequentialDepth q :=
  ParallelQuery20.parallel_depth_lt q h

example {I J : Type} (input pattern : Sum I J → Bool) :
    QromPredecode22.addressMatch input pattern =
      (QromPredecode22.addressMatch (input ∘ Sum.inl) (pattern ∘ Sum.inl) &&
        QromPredecode22.addressMatch (input ∘ Sum.inr) (pattern ∘ Sum.inr)) :=
  QromPredecode22.matches_split input pattern

example {I : Type} [Fintype I] [DecidableEq I] :
    (∑ a : I → Bool, RobustMemory12.flips a) + (∑ a : I → Bool, RobustMemory12.flips a) =
      Fintype.card (I → Bool) * Fintype.card I :=
  RobustMemory12.doubled_uniform_total

example (up down : ℝ) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    Real.sqrt (up * down) ≤ (up + down) / 2 :=
  RydbergMemory13.coupling_le_half_total up down hu hd
