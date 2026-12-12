module

import QatlibQuantumCircuits.Papers.FockZx24.LadderCoefficients
import QatlibQuantumCircuits.Papers.FlowRewrite23.OddNeighborhood
import QatlibQuantumCircuits.Papers.FaultTolZx24.ParityWebs
import QatlibQuantumCircuits.Papers.DynamicalZx26.EncodedProducts
import QatlibQuantumCircuits.Papers.PathEquiv24.SubpathRegroup
import QatlibQuantumCircuits.Papers.ZxPartition24.BoundaryTable
import QatlibQuantumCircuits.Papers.XebTensor22.LinearBenchmark
import QatlibQuantumCircuits.Papers.ZxReview26.MetricDominance

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example (f : ℕ → ℝ) :
    FockZx24.annihilate (FockZx24.create f) 0 - FockZx24.create (FockZx24.annihilate f) 0 = f 0 :=
  FockZx24.ladder_commutator f 0

example {V : Type} [Fintype V] (G : SimpleGraph V) (support : V → ZMod 2) (v : V) :
    FlowRewrite23.oddBit G (support + support) v = 0 :=
  FlowRewrite23.odd_bit_double G support v

example {Node Wire : Type} {edges : Node → Finset Wire} {a b : Wire → ZMod 2}
    (ha : FaultTolZx24.EvenIncidence edges a) (hb : FaultTolZx24.EvenIncidence edges b) :
    FaultTolZx24.EvenIncidence edges (a + b) :=
  FaultTolZx24.even_incidence_add ha hb

example {L P : Type} [Fintype L] [DecidableEq L] [Fintype P]
    (U : Matrix P L ℂ) (h : Uᴴ * U = 1) :
    DynamicalZx26.encoded U 1 * DynamicalZx26.encoded U 1 = DynamicalZx26.encoded U 1 :=
  DynamicalZx26.encoded_identity_idempotent U h

example {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq Y]
    (output : P → Y) (weight : P → ℂ) (test : Y → ℂ) :
    (∑ label, test label * PathEquiv24.subpathAmplitude output weight label) =
      ∑ p, test (output p) * weight p :=
  PathEquiv24.continue_subpaths output weight test

example {R A B C D : Type} [Semiring R] [Fintype B] [Fintype C]
    (L : Matrix A B R) (M : Matrix B C R) (N : Matrix C D R) (a : A) (d : D) :
    ((L * M) * N) a d = ∑ b, ∑ c, L a b * M b c * N c d :=
  ZxPartition24.cached_pair_contraction L M N a d

example {Label : Type} (dimension : ℝ) (probability : Label → ℝ) (samples : List Label)
    (h : samples ≠ []) :
    (samples.length : ℝ) * (XebTensor22.linearXeb dimension probability samples + 1) =
      dimension * (samples.map probability).sum :=
  XebTensor22.shifted_xeb_sum dimension probability samples h

example {I : Type} [Fintype I] (weight old new : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (h : ∀ i, new i ≤ old i) (i : I) (hi : 0 < weight i) (better : new i < old i) :
    (∑ j, weight j * new j) < ∑ j, weight j * old j :=
  ZxReview26.weighted_cost_strict weight old new hw h i hi better
