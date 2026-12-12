module

import QatlibQuantumCircuits.Papers.RbTutorial25.PureDepolarizing
import QatlibQuantumCircuits.Papers.CharacterRb21.OrderTwoProjectors
import QatlibQuantumCircuits.Papers.CircuitRb18.CenteredFidelity
import QatlibQuantumCircuits.Papers.CorrDephase20.TwoStepSigns
import QatlibQuantumCircuits.Papers.RbConfidence15.LogBudget
import QatlibQuantumCircuits.Papers.NmrRb08.QuarterTurns
import QatlibQuantumCircuits.Papers.KnillRb07.RandomPauliReadout
import QatlibQuantumCircuits.Papers.RemoteCnot25.DarkState

open QatlibQuantumCircuits
open scoped Matrix BigOperators InnerProductSpace

example {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : P * P = P) (htr : P.trace = 1) (p : ℂ) :
    ((p • P + ((1 - p) / (Fintype.card V : ℂ)) • (1 : Matrix V V ℂ)) * P).trace =
      p + (1 - p) / (Fintype.card V : ℂ) :=
  RbTutorial25.depolarizing_projector_overlap P hP htr p

example {A : Type} [Ring A] [Algebra ℂ A] (u : A) (h : u * u = 1) :
    CharacterRb21.trivialProjector u * CharacterRb21.trivialProjector u =
      CharacterRb21.trivialProjector u :=
  (CharacterRb21.order_two_idempotent u h).1

example {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : I → ℝ) (x : I → V) (c : V) (f g : V →ₗ[ℝ] V) (h₁ : ∑ i, w i = 1)
    (h₀ : ∑ i, w i • x i = 0) (hf : f c = c) (hg : g c = c) :
    (∑ i, w i * ⟪f (c + x i), g (c + x i)⟫_ℝ) =
      ⟪c, c⟫_ℝ + ∑ i, w i * ⟪f (x i), g (x i)⟫_ℝ :=
  CircuitRb18.average_centered_overlap w x c f g h₁ h₀ hf hg

example (a b : ℝ) : Real.exp (-2 * a) ≤ CorrDephase20.twoStepPauli a b :=
  CorrDephase20.uncorrelated_two_step_le a b

example {H δ : ℝ} (h₀ : 0 < H) (h₁ : H < 1) (hδ : 0 < δ) (n : ℕ) :
    2 * H ^ n ≤ δ ↔ Real.log (2 / δ) / (-Real.log H) ≤ (n : ℝ) :=
  RbConfidence15.concentration_budget_iff h₀ h₁ hδ n

example (axis : Fin 3) (v : Fin 3 → ℝ) :
    NmrRb08.quarter axis (NmrRb08.quarter axis v) = NmrRb08.pauliFrame axis v :=
  NmrRb08.quarter_twice axis v

example (fixed pulse : ℝ) (n : ℕ) :
    (KnillRb07.noiseStep pulse)^[n] (fixed / 2) = (1 - (1 - fixed) * (1 - pulse) ^ n) / 2 :=
  KnillRb07.repeated_pulse_error fixed pulse n

example (angle : ℝ) : RemoteCnot25.darkState angle 1 = 0 ∧
    (∑ i, RemoteCnot25.darkState angle i ^ 2) = 1 :=
  RemoteCnot25.dark_state_unit_weight angle
