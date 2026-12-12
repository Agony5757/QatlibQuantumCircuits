module

import QatlibQuantumCircuits.Papers.TomogRb13.UnitalBlocks
import QatlibQuantumCircuits.Papers.RbFourier19.CharacterConvolution
import QatlibQuantumCircuits.Papers.CharRb19.WeightedTrace
import QatlibQuantumCircuits.Papers.MirrorRb23.TwoBlockDepth
import QatlibQuantumCircuits.Papers.UniversalRb22.ContractingRemainder
import QatlibQuantumCircuits.Papers.FiniteGate25.TwoStepDeterminant
import QatlibQuantumCircuits.Papers.CorrelatedRb20.TwoSubsystemWeights
import QatlibQuantumCircuits.Papers.SolidQubit08.ProcessOverlap

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (after : V →ₗ[K] V) (before : V ≃ₗ[K] V) (a b v : V) :
    (TomogRb13.tracePreservingBlock after a
      (TomogRb13.tracePreservingBlock before.toLinearMap b (0, before.symm v))).2 = after v :=
  TomogRb13.reconstruct_traceless_block after before a b v

example {G A : Type} [Group G] [Fintype G] [Semiring A] [Algebra ℂ A]
    (χ : G →* ℂ) (f g : G → A) :
    RbFourier19.characterSum χ (RbFourier19.convolutionSum f g) =
      RbFourier19.characterSum χ f * RbFourier19.characterSum χ g :=
  RbFourier19.character_sum_convolution χ f g

example {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (P : I → Matrix V V ℂ) (E : Matrix V V ℂ) (h : ∑ i, P i = 1) :
    (∑ i, (P i * E).trace) = E.trace :=
  CharRb19.sector_trace_sum P E h

example {A : Type} [Ring A] [Algebra ℝ A] (P Q : A)
    (pp : P * P = P) (qq : Q * Q = Q) (pq : P * Q = 0) (qp : Q * P = 0)
    (u f : ℝ) (m : ℕ) :
    (P + u • Q) ^ m * (P + f • Q) = P + (u ^ m * f) • Q :=
  MirrorRb23.projector_depth P Q pp qq pq qp u f m

example {V : Type} [NormedAddCommGroup V] (op : V → V) {γ : ℝ} (hγ : 0 ≤ γ)
    (bound : ∀ v, ‖op v‖ ≤ γ * ‖v‖) (v : V) (n : ℕ) :
    ‖op^[n] v‖ ≤ γ ^ n * ‖v‖ :=
  UniversalRb22.remainder_iterate_le op γ hγ bound v n

example (s t c p : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (8 : ℝ) • (Matrix.diagonal ![s, t] * FiniteGate25.filterBlock c p)).det =
      (1 + 8 * s * c) * (1 + 8 * t * c) - 16 * s * t * p ^ 2 :=
  FiniteGate25.diagonal_covariance_determinant s t c p

example (w : Fin 2 → Fin 2 → ℝ) :
    w 1 1 = 9 / 16 * (CorrelatedRb20.rate w 1 1 - CorrelatedRb20.rate w 1 0 -
      CorrelatedRb20.rate w 0 1 + CorrelatedRb20.rate w 0 0) :=
  CorrelatedRb20.joint_weight_from_rates w

example (dimension processFidelity : ℝ) (h : dimension + 1 ≠ 0) :
    1 - (dimension * processFidelity + 1) / (1 + dimension) =
      dimension / (dimension + 1) * (1 - processFidelity) :=
  SolidQubit08.average_error_from_process_error dimension processFidelity h
