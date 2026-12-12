module

import QatlibQuantumCircuits.Papers.DriftRb15.MixedDecay
import QatlibQuantumCircuits.Papers.BlindRb25.EqualRateMemory
import QatlibQuantumCircuits.Papers.ScaleMirror22.HammingWeights
import QatlibQuantumCircuits.Papers.VariantsUrb24.CenteredPurity
import QatlibQuantumCircuits.Papers.RobustTomog15.CliffordOverlaps
import QatlibQuantumCircuits.Papers.AtomArrayRb23.SurvivalReadout
import QatlibQuantumCircuits.Papers.AcceleratedRb14.SingleShotMixture
import QatlibQuantumCircuits.Papers.CrossEcho20.CommutingEcho

open QatlibQuantumCircuits
open scoped BigOperators

example {I : Type} [Fintype I] (w p : I → ℝ) (h : ∑ i, w i = 1)
    (nonnegative : ∀ i, 0 ≤ w i) (i : I) (hi : 0 < w i) (hne : p i ≠ ∑ j, w j * p j) :
    (∑ i, w i * p i) ^ 2 < ∑ i, w i * p i ^ 2 :=
  DriftRb15.mixture_exceeds_single_rate w p h nonnegative i hi hne

example {S : Type} [Fintype S] (r : ℝ) (kernel : ℕ → S → S → ℝ) (init : S → ℝ)
    (h : ∀ t i, ∑ j, kernel t i j = 1) (depth : ℕ) :
    (∑ j, BlindRb25.memory r kernel init depth j) = r ^ depth * ∑ j, init j :=
  BlindRb25.equal_rate_memory_sum r kernel init h depth

example (n : ℕ) (q t : ℝ) :
    (∑ k ∈ Finset.range (n + 1), t ^ k * (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)) =
      (t * q + (1 - q)) ^ n :=
  ScaleMirror22.binomial_hamming_moment n q t

example {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (ρ : Matrix V V ℂ) (hρ : ρ.trace = 1) :
    (ρ - (Fintype.card V : ℂ)⁻¹ • (1 : Matrix V V ℂ)).trace = 0 :=
  VariantsUrb24.centered_trace_zero ρ hρ

example (d a : ℝ) (h : d ^ 2 - 1 ≠ 0) :
    1 + (d ^ 2 - 1) * ((a - 1) / (d ^ 2 - 1)) = a :=
  RobustTomog15.overlap_from_decay d a h

example (p fp fn : ℝ) (h : 1 - fp - fn ≠ 0) :
    ((1 - fn) * p + fp * (1 - p) - fp) / (1 - fp - fn) = p :=
  AtomArrayRb23.correct_conditional_binary p fp fn h

example (p a b z₁ z₂ : ℝ) (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    ((p * a / z₁) * b) / (z₂ / z₁) = (p * a * b) / z₂ :=
  AcceleratedRb14.two_observations_posterior p a b z₁ z₂ h₁ h₂

example {A : Type} [Ring A] (g e : A) (h : g * e = e * g) :
    (g + e) * (g - e) = g * g - e * e :=
  CrossEcho20.commuting_error_pair g e h
