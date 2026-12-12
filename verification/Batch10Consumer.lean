module

import QatlibQuantumCircuits.Papers.CoherentState18.PurityCertificate
import QatlibQuantumCircuits.Papers.DiagDepth22.StageCounts
import QatlibQuantumCircuits.Papers.ErrorCraft24.SignedOuterPair
import QatlibQuantumCircuits.Papers.FewerT25.MonomialCount
import QatlibQuantumCircuits.Papers.FloatGear13.GearboxSuccess
import QatlibQuantumCircuits.Papers.PracticalRL24.CurriculumWitness
import QatlibQuantumCircuits.Papers.RandomSk25.EnsembleDistance
import QatlibQuantumCircuits.Papers.SpinOrbit20.BitFlipChannel

open QatlibQuantumCircuits
open scoped BigOperators

example {ι : Type*} [Fintype ι] (goal trial : ι → ℝ)
    (h : (∑ i, trial i ^ 2) ≤ ∑ i, goal i ^ 2)
    (equal : (∑ i, goal i * trial i) = ∑ i, goal i ^ 2) : trial = goal :=
  (CoherentState18.expectation_overlap_bound goal trial h).2 equal

example (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ (i + 1) : ℕ) = 2 ^ (n + 1) - 2 :=
  DiagDepth22.cnot_stages n

example {ι : Type*} (base shift : ι → ℝ) :
    (1 / 2 : ℝ) • (ErrorCraft24.outer (base + shift) + ErrorCraft24.outer (base - shift)) =
      ErrorCraft24.outer base + ErrorCraft24.outer shift :=
  ErrorCraft24.signed_pair_average base shift

example (n : ℕ) :
    (∑ i ∈ Finset.Ico 2 (n + 1), n.choose i) = 2 ^ n - n - 1 :=
  FewerT25.nonlinear_monomial_count n

example (angle : ℝ) : 1 / 2 ≤ FloatGear13.success angle :=
  (FloatGear13.success_bounds angle).1

example {G : Type*} [Group G] {allowed : Set G}
    (closed : ∀ gate ∈ allowed, gate⁻¹ ∈ allowed)
    (seed : List G) (eligible : ∀ gate ∈ seed, gate ∈ allowed) :
    ∃ actions : List G, actions.length ≤ seed.length ∧
      (∀ gate ∈ actions, gate ∈ allowed) ∧ (seed ++ actions).prod = 1 :=
  PracticalRL24.bounded_reduction closed seed eligible seed.length le_rfl

example {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weights : ι → ℝ) (outputs : ι → E) (target : E) (positive : ∀ i, 0 ≤ weights i)
    (total : ∑ i, weights i = 1) :
    ‖(∑ i, weights i • outputs i) - target‖ ≤ ∑ i, weights i * ‖outputs i - target‖ :=
  RandomSk25.convex_average_error weights outputs target positive total

example (p : ℝ) (state : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (SpinOrbit20.bitFlip p state) = Matrix.trace state :=
  SpinOrbit20.bitFlip_trace p state
