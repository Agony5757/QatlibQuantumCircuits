module

import QatlibQuantumCircuits.Papers.AdaptiveQprc23.OneBitInverse
import QatlibQuantumCircuits.Papers.BayesianRb18.TwoShotLikelihood
import QatlibQuantumCircuits.Papers.CharGates11.PrefixCoordinates
import QatlibQuantumCircuits.Papers.GaugeRb17.DepolarizingContrast
import QatlibQuantumCircuits.Papers.GroverRc25.MixtureDistance
import QatlibQuantumCircuits.Papers.InfidelityRb18.RankOneBounds
import QatlibQuantumCircuits.Papers.PassiveBoson24.FockDimension
import QatlibQuantumCircuits.Papers.PauliCorr26.TwoLayerEigenvalue

open QatlibQuantumCircuits
open scoped BigOperators

example (p a b : ℝ) (h : 2 * p - 1 ≠ 0) :
    AdaptiveQprc23.xorMix (AdaptiveQprc23.correction p)
      (AdaptiveQprc23.xorMix (p, 1 - p) (a, b)) = (a, b) :=
  AdaptiveQprc23.correct_readout p a b h

example {S : Type} [Fintype S] (w q : S → ℝ) :
    (∑ s, w s * (2 * q s * (1 - q s))) =
      2 * ((∑ s, w s * q s) - ∑ s, w s * q s ^ 2) :=
  BayesianRb18.one_of_two_likelihood w q

example {G : Type} [Group G] (prior : G) (labels : List G) :
    CharGates11.prefixes prior (CharGates11.increments prior labels) = labels :=
  CharGates11.prefixes_increments prior labels

example (scale : ℝ) :
    GaugeRb17.scaledInfidelity 0 scale = GaugeRb17.scaledInfidelity 0 1 :=
  GaugeRb17.zero_rate_equal scale

example {X S : Type} [Fintype X] [Fintype S] (w : S → ℝ)
    (p : S → X → ℝ) (q : X → ℝ) (hw : ∀ s, 0 ≤ w s) (h : ∑ s, w s = 1) :
    GroverRc25.variation (fun x => ∑ s, w s * p s x) q ≤
      ∑ s, w s * GroverRc25.variation (p s) q :=
  GroverRc25.mixture_variation_le w p q hw h

example (β s x y : ℝ) (hβ : 0 ≤ β) (hu : s ^ 2 = 1 - β ^ 2)
    (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    InfidelityRb18.fidelityFactor β s x y ≤ (1 + β) / 2 :=
  InfidelityRb18.fidelity_upper β s x y hβ hu hxy

example (m n : ℕ) :
    Fintype.card (PassiveBoson24.Occupations m n) = (n + m - 1).choose n :=
  PassiveBoson24.occupation_count m n

example (θ : ℝ) : PauliCorr26.pauliFactor true θ = Real.cos (2 * θ) :=
  PauliCorr26.factor_eq true θ
