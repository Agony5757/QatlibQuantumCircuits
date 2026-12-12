module

import QatlibQuantumCircuits.Papers.UnitaryCorr22.BasisInvariance
import QatlibQuantumCircuits.Papers.GateDepRb18.ResidualProduct
import QatlibQuantumCircuits.Papers.LeakageRb15.TwoPopulations
import QatlibQuantumCircuits.Papers.MbqcRb16.ClusterMeasurement
import QatlibQuantumCircuits.Papers.SteaneRc23.CoherentPair
import QatlibQuantumCircuits.Papers.VqeZne23.TwoNoiseLevels
import QatlibQuantumCircuits.Papers.QiteRc22.RescaledObservable
import QatlibQuantumCircuits.Papers.HybridRb20.EpcDifferences

open QatlibQuantumCircuits
open scoped BigOperators Matrix

example {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (T : Matrix Y X ℝ) (L : Matrix Y Y ℝ) (R : Matrix X X ℝ)
    (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    ((L * T * Rᵀ)ᵀ * (L * T * Rᵀ)).trace = (Tᵀ * T).trace :=
  UnitaryCorr22.block_trace_orthogonal T L R hL hR

example {G A : Type} [Fintype G] [NormedRing A] [NormOneClass A]
    (n : ℕ) (w : G → ℝ) (δ : G → A) (hw : ∀ g, 0 ≤ w g) :
    (∑ u : Fin n → G, (∏ i, w (u i)) * ‖(List.ofFn fun i => δ (u i)).prod‖) ≤
      (∑ g, w g * ‖δ g‖) ^ n :=
  GateDepRb18.identical_residual_norm_le n w δ hw

example (a b start : ℝ) (h : a + b ≠ 0) (n : ℕ) :
    LeakageRb15.iterate a b start n = b / (a + b) + (1 - a - b) ^ n * (start - b / (a + b)) :=
  LeakageRb15.population_closed_form a b start h n

example (input : Fin 2 → ℂ) (phase : ℂ) (i : Fin 2) :
    MbqcRb16.measured input phase true i = MbqcRb16.measured input phase false (Fin.rev i) :=
  MbqcRb16.negative_outcome_swap input phase i

example (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
  (SteaneRc23.rotation_weights θ).2.2

example (a b e r₁ r₂ : ℝ) (h : r₂ ≠ r₁) :
    r₂ / (r₂ - r₁) * (a + b * r₁ * e) - r₁ / (r₂ - r₁) * (a + b * r₂ * e) = a :=
  VqeZne23.affine_intercept a b e r₁ r₂ h

example {P : Type} [Fintype P] (w expectation : P → ℝ) {d : ℝ} (h : d ≠ 0) :
    (∑ p, w p * (d * expectation p)) / d = ∑ p, w p * expectation p :=
  QiteRc22.uniform_attenuation_rescales w expectation h

example (offset amplitude decay : ℝ) (m : ℕ)
    (h : HybridRb20.survival offset amplitude decay (m + 1) -
      HybridRb20.survival offset amplitude decay m ≠ 0) :
    (1 - (HybridRb20.survival offset amplitude decay (m + 2) -
        HybridRb20.survival offset amplitude decay (m + 1)) /
      (HybridRb20.survival offset amplitude decay (m + 1) -
        HybridRb20.survival offset amplitude decay m)) / 2 =
        (1 - decay) / 2 :=
  HybridRb20.epc_from_three_samples offset amplitude decay m h
