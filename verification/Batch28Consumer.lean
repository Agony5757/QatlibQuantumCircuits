module

import QatlibQuantumCircuits.Papers.MeierRb18.ClosedWords
import QatlibQuantumCircuits.Papers.ApproxRb18.PrefixVariation
import QatlibQuantumCircuits.Papers.BalancedPauli25.RestrictedSigns
import QatlibQuantumCircuits.Papers.ReadoutRc23.DiagonalAverage
import QatlibQuantumCircuits.Papers.SymmTwirl24.InvariantComponent
import QatlibQuantumCircuits.Papers.QaoaFrames25.IsingExpectation
import QatlibQuantumCircuits.Papers.OscillatingRb22.ParitySurvival
import QatlibQuantumCircuits.Papers.SpinBosonRb25.RefreshedBath

open QatlibQuantumCircuits
open scoped BigOperators Matrix

example {G : Type} [Group G] (before after : List G) (selected err : G) :
    (MeierRb18.execute after * selected * MeierRb18.execute before)⁻¹ *
      (MeierRb18.execute after * err * selected * MeierRb18.execute before) =
        (MeierRb18.execute before)⁻¹ * (selected⁻¹ * err * selected) * MeierRb18.execute before :=
  MeierRb18.single_fault_input_frame before after selected err

example {G : Type} [Group G] [Fintype G] (p q : G → ℝ) (u : ℝ) :
    (∑ word : G × G, |p word.1 * q word.2 - u|) =
      ∑ path : G × G, |p path.1 * q (path.2 * path.1⁻¹) - u| :=
  ApproxRb18.two_prefixes_variation p q u

example {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {copies : ℕ}
    (sample : I ≃ ((V → ZMod 2) × Fin copies)) {mask : V → ZMod 2} (h : mask ≠ 0) (a : ℂ) :
    (∑ i, GraphicalCss23.paritySign (mask ⬝ᵥ (sample i).1) * a) / (Fintype.card I : ℂ) = 0 :=
  BalancedPauli25.balanced_transfer_zero sample h a

example (a : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • (a + Matrix.diagonal ReadoutRc23.zPhase * a * Matrix.diagonal ReadoutRc23.zPhase) =
      Matrix.diagonal (fun i => a i i) :=
  ReadoutRc23.average_z_conjugation a

example {G A : Type} [Group G] [Fintype G] [Semiring A] [Module ℝ A]
    (rep : G →* Aˣ) (z : A) (w : ℝ) (h : ∀ g : G, (rep g : A) * z = z * (rep g : A)) :
    (w / (Fintype.card G : ℝ)) • SkIrrep17.conjugateSum rep z = w • z :=
  SymmTwirl24.commuting_component_average rep z w h

example {X : Type} [Fintype X] (p q energy : X → ℝ) {bound : ℝ}
    (h : ∀ x, |energy x| ≤ bound) :
    |(∑ x, p x * energy x) - ∑ x, q x * energy x| ≤ bound * ∑ x, |p x - q x| :=
  QaoaFrames25.expectation_error_le p q energy h

example (a b rate : ℝ) (hr : 0 ≤ rate) (h₀ : b + a = 1)
    (h₁ : b + a * rate = 0) : b + a * rate ^ 2 ≠ 1 :=
  OscillatingRb22.alternating_not_nonnegative_decay b a rate hr h₀ h₁

example {overlap : ℝ} (hl : -1 ≤ overlap) (hu : overlap < 1) :
    |(1 + 2 * overlap) / 3| < 1 :=
  SpinBosonRb25.refreshed_factor_abs_lt_one hl hu
