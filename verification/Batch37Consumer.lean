module

import QatlibQuantumCircuits.Papers.MarkovRb24.VarianceAveraging
import QatlibQuantumCircuits.Papers.DirectTheory25.GaugePowers
import QatlibQuantumCircuits.Papers.IsingRb17.IndependentSites
import QatlibQuantumCircuits.Papers.KostantRb26.DiagonalImmanant
import QatlibQuantumCircuits.Papers.IteratedRb15.CoherentCoefficient
import QatlibQuantumCircuits.Papers.TRb16.PhasePairs
import QatlibQuantumCircuits.Papers.ControlledS21.ConditionalPhase
import QatlibQuantumCircuits.Papers.SingleRef26.TwoReferenceDecay

open QatlibQuantumCircuits Filter Topology
open scoped BigOperators Matrix

example {X : Type} [Fintype X] (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∑ x, w x = 1) (c : ℝ) :
    ((∑ x, w x * f x) - c) ^ 2 ≤ ∑ x, w x * (f x - c) ^ 2 :=
  MarkovRb24.conditional_average_sq_le w f hw h c

example {A : Type} [Monoid A] (g : Aˣ) (M : A) (n : ℕ) :
    (((g : A) * M) * (g⁻¹ : Aˣ)) ^ n = (g : A) * M ^ n * (g⁻¹ : Aˣ) :=
  DirectTheory25.gauge_power g M n

example (d phase : ℂ) :
    (∑ i, IsingRb17.siteWeight d phase i) = 1 + 2 * d * Complex.cos phase :=
  IsingRb17.site_weight_sum d phase

example {I : Type} [Fintype I] [DecidableEq I] (χ : Equiv.Perm I → ℂ) (d : I → ℂ) :
    KostantRb26.immanant χ (Matrix.diagonal d) = χ 1 * ∏ i, d i :=
  KostantRb26.diagonal_immanant χ d

example (r : ℝ) :
    Tendsto (fun t : ℝ => (1 - IteratedRb15.coherentSignal r t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (r ^ 2 / 3)) :=
  IteratedRb15.coherent_quadratic_coefficient r

example {ω : ℂ} (h : ω ^ 2 = Complex.I) :
    TRb16.phaseMatrix ω ^ 2 = TRb16.phaseMatrix Complex.I :=
  TRb16.t_square_s h

example : ControlledS21.conditionalPhase Complex.I ^ 2 = ControlledS21.conditionalPhase (-1) :=
  ControlledS21.cs_square_cz

example (p : ℝ) :
    SingleRef26.twoReferences (p ^ 2) (p ^ 2) - (SingleRef26.twoReferences p p) ^ 2 =
      (30 / 169) * (p - p ^ 2) ^ 2 :=
  SingleRef26.equal_rates_second_gap p
