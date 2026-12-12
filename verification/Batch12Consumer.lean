module

import QatlibQuantumCircuits.Papers.AbInitio22.HillClimb
import QatlibQuantumCircuits.Papers.BoxGate23.SineReflection
import QatlibQuantumCircuits.Papers.DickeSplit25.DivideWeights
import QatlibQuantumCircuits.Papers.MultiCtrlDepth24.DyadicDepth
import QatlibQuantumCircuits.Papers.ProbSynth23.PhaseMixture
import QatlibQuantumCircuits.Papers.QueryBound25.SubsetDeviation
import QatlibQuantumCircuits.Papers.RecursiveCartan25.CartanSquare
import QatlibQuantumCircuits.Papers.SparseMixed24.GlobalPhaseObstruction

open QatlibQuantumCircuits
open scoped BigOperators Interval

example {State Cost : Type*} [DecidableEq State] [LinearOrder Cost]
    (candidates : Finset State) (current : State) (cost : State → Cost) :
    ∃ next ∈ insert current candidates, cost next ≤ cost current :=
  let ⟨next, membership, improvement, _⟩ :=
    AbInitio22.exists_nonincreasing_choice candidates current cost
  ⟨next, membership, improvement⟩

example (n m p : ℕ) (parity : Even (n + m + p)) :
    2 * (∫ x in (0 : ℝ)..1, BoxGate23.overlap n m p x) = 0 :=
  BoxGate23.even_triple_coefficient_zero n m p parity

example (m n k : ℕ) (feasible : k ≤ m + n) :
    (∑ i ∈ Finset.antidiagonal k,
      (Real.sqrt (((m.choose i.1 : ℝ) * (n.choose i.2 : ℝ)) / ((m + n).choose k : ℝ))) ^ 2) = 1 :=
  DickeSplit25.divide_weights_normalized m n k feasible

example (depth : ℕ → ℕ) (h : ∀ k, depth (k + 1) ≤ 8 * depth k + 4) (k : ℕ) :
    7 * depth k + 4 ≤ 8 ^ k * (7 * depth 0 + 4) :=
  MultiCtrlDepth24.dyadic_depth_bound depth h k

example (angle : ℝ) :
    ‖1 - ProbSynth23.meanPhase angle‖ = ‖(1 : ℂ) - Complex.exp ((angle : ℂ) * Complex.I)‖ ^ 2 / 2 :=
  ProbSynth23.mixed_phase_quadratic angle

example {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] (blocks : ι → V) (s : Finset ι) :
    ‖∑ i ∈ s, blocks i‖ ≤ ∑ i, ‖blocks i‖ :=
  QueryBound25.subset_norm_le blocks s

example {G : Type*} [Group G] (theta : G ≃* G) (l a r : G)
    (leftFixed : theta l = l) (middleInverted : theta a = a⁻¹) (rightFixed : theta r = r) :
    (l * a * r) * theta ((l * a * r)⁻¹) = l * a ^ 2 * l⁻¹ :=
  RecursiveCartan25.cartan_square theta l a r leftFixed middleInverted rightFixed

example (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬∃ phase : ℂ, a = phase * (-a) ∧ b = phase * b :=
  SparseMixed24.component_flip_not_global a b ha hb
