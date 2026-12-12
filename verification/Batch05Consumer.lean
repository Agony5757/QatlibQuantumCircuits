module

import QatlibQuantumCircuits.Papers.AutoCorrect12.BathProjection
import QatlibQuantumCircuits.Papers.CliffordReflect13.UnitaryDilation
import QatlibQuantumCircuits.Papers.CoherentEuler22.PhaseOffsets
import QatlibQuantumCircuits.Papers.ControlledU03.SwapBudget
import QatlibQuantumCircuits.Papers.GeneticMut25.WordEdits
import QatlibQuantumCircuits.Papers.NeuralClifford25.SquaredMean
import QatlibQuantumCircuits.Papers.ProjectiveGhz21.StarFanout
import QatlibQuantumCircuits.Papers.SkImplement06.LocalNets

open QatlibQuantumCircuits
open scoped Matrix

example {γ : ℝ} (hγ : 0 < γ) (n : ℕ)
    (h : Real.pi - (n : ℝ) * γ ≤ Real.pi / 2 - Real.pi / 2 - Real.pi / 2) :
    ⌈(3 * Real.pi / 2) / γ⌉₊ ≤ n :=
  ControlledU03.swap_budget hγ n (.inr h)

example (U : Matrix (Fin 2) (Fin 2) ℂ) (right : U * Uᴴ = 1) (left : Uᴴ * U = 1) :
    CliffordReflect13.dilation U * CliffordReflect13.dilation U = 1 :=
  CliffordReflect13.dilation_sq U right left

example {G : Type*} [Group G] [PseudoMetricSpace G] (a b : Set G)
    (left_dist : ∀ g x y : G, dist (g * x) (g * y) = dist x y)
    (ha : SkImplement06.LocalNet a 1 (1/2)) (hb : SkImplement06.LocalNet b (1/2) (1/4)) :
    SkImplement06.LocalNet {x | ∃ c ∈ a, ∃ d ∈ b, c * d = x} 1 (1/4) :=
  SkImplement06.telescope left_dist ha hb le_rfl

example {E B : Type*} [AddCommGroup E] [AddCommGroup B]
    (reduce : E →+ B) (embed : B →+ E) (split : Function.LeftInverse reduce embed)
    (error : E) :
    reduce (AutoCorrect12.removeBath reduce embed error) = 0 :=
  AutoCorrect12.reduced_residual reduce embed split error

example {G : Type*} [Group G] (Z : ℝ → G)
    (compose : ∀ x y : ℝ, Z (x + y) = Z x * Z y) (X : G) (q : ℝ) :
    Z (2 - 1) * (Z 1 * X * Z q) * Z (3 - q - 1) * (Z 1 * X * Z q) * Z (4 - q) =
      Z 2 * X * Z 3 * X * Z 4 :=
  CoherentEuler22.correct_phase_offsets Z compose X 2 3 4 1 q

example : ProjectiveGhz21.fanout 1 (List.replicate 4 0) = List.replicate 4 1 :=
  ProjectiveGhz21.fanout_clean 1 4

example (z : ℂ) (nz : z ≠ 0) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (z • U) 0 1 ^ 2 / NeuralClifford25.squaredMean (z • U) =
      U 0 1 ^ 2 / NeuralClifford25.squaredMean U :=
  NeuralClifford25.normalized_square z nz U 0 1

example {G : Type*} [Monoid G] (front back : List G) (a b : G) (h : a * b = b * a) :
    (front ++ [a, b] ++ back).prod = (front ++ [b, a] ++ back).prod :=
  GeneticMut25.swap_commuting front back h
