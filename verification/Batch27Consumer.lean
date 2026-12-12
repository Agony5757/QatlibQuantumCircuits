module

import QatlibQuantumCircuits.Papers.NoiseTailor16.DressedCycles
import QatlibQuantumCircuits.Papers.NoiseSupp22.IndependentAverage
import QatlibQuantumCircuits.Papers.TwirlMemory26.HadamardRate
import QatlibQuantumCircuits.Papers.RestrictedRb18.OrbitDecay
import QatlibQuantumCircuits.Papers.FewSamples19.PairedContrast
import QatlibQuantumCircuits.Papers.FullRandom26.BinomialRecord
import QatlibQuantumCircuits.Papers.SpinSpectra19.LogPowerSpectrum
import QatlibQuantumCircuits.Papers.Superconduct21.VariationMixtures

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example {G : Type} [Group G] (cycles : List (G × G))
    (h : NoiseTailor16.finalTwirl (1 : G) cycles = 1) :
    NoiseTailor16.dressedRun (1 : G) cycles = (cycles.reverse.map Prod.fst).prod :=
  NoiseTailor16.dressed_run_preserves_ideal cycles h

example {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype Y]
    (A : I → Matrix Y X ℂ) (B : J → Matrix Z Y ℂ) :
    NoiseSupp22.average (fun ij : I × J => B ij.2 * A ij.1) =
      NoiseSupp22.average B * NoiseSupp22.average A :=
  NoiseSupp22.average_independent_cycles A B

example {integratedRate : ℝ} (h : 0 < integratedRate) :
    TwirlMemory26.inferredYRate integratedRate < 0 :=
  TwirlMemory26.inferred_y_rate_negative h.ne'

example {I : Type} [Fintype I] (weights : I → ℝ) (signChanges : I → Bool)
    (h : ∑ i, weights i = 1) :
    (∑ i, if signChanges i then -weights i else weights i) =
      1 - 2 * ∑ i ∈ Finset.univ.filter (fun j => signChanges j = true), weights i :=
  RestrictedRb18.pauli_eigenvalue_from_anticommuting_weight weights signChanges h

example {V : Type} [Fintype V] (ρ σ : Matrix V V ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    (FewSamples19.contrast ρ σ).trace = 0 :=
  FewSamples19.contrast_traceless ρ σ (hρ.trans hσ.symm)

example (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), FullRandom26.countMass n p k) = 1 :=
  FullRandom26.count_mass_normalized n p

example {amplitude f₁ f₂ unit exponent : ℝ}
    (ha : 0 < amplitude) (h₁ : 0 < f₁) (h₂ : 0 < f₂) (hu : 0 < unit) :
    Real.log (SpinSpectra19.spectrum amplitude f₁ unit exponent) -
      Real.log (SpinSpectra19.spectrum amplitude f₂ unit exponent) =
      exponent * (Real.log f₂ - Real.log f₁) :=
  SpinSpectra19.log_spectrum_difference ha h₁ h₂ hu

example {I X : Type} [Fintype I] [Fintype X]
    (weights : I → ℝ) (observed : I → X → ℝ) (target : X → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (h : ∑ i, weights i = 1) :
    Superconduct21.variation (fun x => ∑ i, weights i * observed i x) target ≤
      ∑ i, weights i * Superconduct21.variation (observed i) target :=
  Superconduct21.variation_mixture_le weights observed target hw h
