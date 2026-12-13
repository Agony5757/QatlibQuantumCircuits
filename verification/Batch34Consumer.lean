module

import QatlibQuantumCircuits.Papers.StabilizerRb21.GroupVerification
import QatlibQuantumCircuits.Papers.DihedralRb15.AffinePermutations
import QatlibQuantumCircuits.Papers.SyntheticRb24.WeightedCircuits
import QatlibQuantumCircuits.Papers.LogicalRb17.ThreeBitLogical
import QatlibQuantumCircuits.Papers.IndividualRb18.IsolatedMode
import QatlibQuantumCircuits.Papers.MultiLayerCb24.ClosedPauliOrbit
import QatlibQuantumCircuits.Papers.ParityDetect26.ChargeDispersion
import QatlibQuantumCircuits.Papers.AnalogueRb19.TimingPhase

open QatlibQuantumCircuits
open scoped BigOperators

example {G V : Type} [Group G] [Fintype G] [AddCommMonoid V] [Module ℂ V]
    (rep : G →* Module.End ℂ V) (v : V) :
    StabilizerRb21.averageAction rep (StabilizerRb21.averageAction rep v) =
      StabilizerRb21.averageAction rep v :=
  StabilizerRb21.average_action_idempotent rep v

example {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (A B : V ≃ₗ[ZMod 2] V) (a b : V) :
    (DihedralRb15.affinePermutation B b).trans (DihedralRb15.affinePermutation A a) =
      DihedralRb15.affinePermutation (B.trans A) (A b + a) :=
  DihedralRb15.affine_permutation_product A B a b

example {I J A : Type} [Fintype I] [Fintype J] [Semiring A] [Algebra ℝ A]
    (observe : A →ₗ[ℝ] ℝ) (w : I → ℝ) (u : J → ℝ) (g : I → A) (f : J → A) :
    observe ((∑ i, w i • g i) * ∑ j, u j • f j) =
      ∑ i, ∑ j, (w i * u j) * observe (g i * f j) :=
  SyntheticRb24.two_synthetic_gates observe w u g f

example (p : ℝ) :
    (1 - 2 * p ^ 2 + (4 / 3) * p ^ 3) -
      (1 - 2 * p + 2 * p ^ 2 - (2 / 3) * p ^ 3) = 2 * p * (1 - p) ^ 2 :=
  LogicalRb17.recovery_gain p

example (phase decay : ℂ) (h : star phase * phase = 1) :
    star phase * (phase * decay) = decay :=
  IndividualRb18.isolate_decay phase decay h

example {V : Type} [AddCommMonoid V] [Module ℝ V]
    (b g : V →ₗ[ℝ] V) (p q : V) (β γ : ℝ) (hb : b p = β • q) (hg : g q = γ • p) (n : ℕ) :
    (g.comp b)^[n] p = (β * γ) ^ n • p :=
  MultiLayerCb24.repeated_closed_orbit b g p q β γ hb hg n

example (charge : ℝ) :
    ParityDetect26.chargeTerm charge (-1) = -ParityDetect26.chargeTerm charge 1 :=
  ParityDetect26.opposite_charge_dispersion charge

example (energy time : ℝ) :
    Complex.exp (-Complex.I * (energy : ℂ) * (time : ℂ)) *
      Complex.exp (Complex.I * (energy : ℂ) * (time : ℂ)) = 1 :=
  AnalogueRb19.matched_duration_cancels energy time
