module

import QatlibQuantumCircuits.Papers.PivotReal14.PivotNeighborhood
import QatlibQuantumCircuits.Papers.QutritStab18.FourierColumns
import QatlibQuantumCircuits.Papers.HeisenbergZx23.TerminalRewrite
import QatlibQuantumCircuits.Papers.ParityPhase20.PullbackSupport
import QatlibQuantumCircuits.Papers.PlateauZx22.PhaseMoments
import QatlibQuantumCircuits.Papers.DynamicEquiv21.EnsembleComposition
import QatlibQuantumCircuits.Papers.ParamEquiv24.TrigReduction
import QatlibQuantumCircuits.Papers.FewBasis17.FinitePathAmplitude

open QatlibQuantumCircuits
open scoped BigOperators Matrix

example {V : Type} (G : SimpleGraph V) {u v w : V} (edge : G.Adj u v)
    (wu : w ≠ u) (wv : w ≠ v) :
    ((GraphZx20.pivot G u v).Adj u w ↔ G.Adj v w) ∧
      ((GraphZx20.pivot G u v).Adj v w ↔ G.Adj u w) := by
  exact ⟨by simpa [wv] using PivotReal14.pivot_first_endpoint G edge wu,
    by simpa [wu] using PivotReal14.pivot_second_endpoint G edge wv⟩

example : (QutritStab18.hadamardᴴ * QutritStab18.hadamard) 0 1 = 0 := by
  simp [QutritStab18.hadamard_gram]

example {Term : Type} {step : Term → Term → Prop}
    (normalizing : ∀ a, ∃ b, Relation.ReflTransGen step a b ∧ HeisenbergZx23.Terminal step b)
    (confluent : ∀ a b c, Relation.ReflTransGen step a b → Relation.ReflTransGen step a c →
      Relation.Join (Relation.ReflTransGen step) b c) (a : Term) :
    ∃! b, Relation.ReflTransGen step a b ∧ HeisenbergZx23.Terminal step b :=
  HeisenbergZx23.existsUnique_terminal_descendant normalizing confluent a

example {V : Type} [Fintype V] [DecidableEq V] (gate : BinaryCircuit.Cnot V)
    (mask x : V → ZMod 2) :
    (mask ⬝ᵥ (gate.parity *ᵥ x) = 1) ↔ (gate.parityᵀ *ᵥ mask) ⬝ᵥ x = 1 := by
  rw [ParityPhase20.cnot_pullback_parity]

example :
    (∫ angle in -Real.pi..Real.pi, PlateauZx22.phaseCoefficient true false angle) /
      ((2 * Real.pi : ℝ) : ℂ) = 0 := by
  simpa using PlateauZx22.phase_average true false

example {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
    (A : I → Matrix Y Y ℂ) (B : J → Matrix Y Y ℂ) (ρ : Matrix Y Y ℂ) :
    DynamicEquiv21.ensembleMap (fun ji : J × I => B ji.1 * A ji.2) ρ =
      DynamicEquiv21.ensembleMap B (DynamicEquiv21.ensembleMap A ρ) :=
  (DynamicEquiv21.ensembleMap_comp A B ρ).symm

example (θ : ℝ) :
    (1 + Real.sin θ) * (1 - Real.sin θ) = Real.cos θ ^ 2 := by
  have h := ParamEquiv24.reduce_sine_product θ 1 1 1 (-1)
  linear_combination h

example {X P Y : Type} [Fintype P]
    (F : Matrix P X ℂ) (G : Matrix Y P ℂ) (perm : Equiv.Perm P) (x : X) (y : Y) :
    (G.submatrix id perm * F) y x = ∑ j, G y (perm j) * F j x :=
  FewBasis17.permuted_path_expansion F G perm x y

example {Term : Type} {step : Term → Term → Prop}
    (confluent : ∀ a b c, Relation.ReflTransGen step a b → Relation.ReflTransGen step a c →
      Relation.Join (Relation.ReflTransGen step) b c) {a b c : Term}
    (ab : Relation.ReflTransGen step a b) (ac : Relation.ReflTransGen step a c)
    (hb : HeisenbergZx23.Terminal step b) (hc : HeisenbergZx23.Terminal step c) : b = c :=
  HeisenbergZx23.terminal_descendants_eq confluent ab ac hb hc

example {V : Type} [Fintype V] [DecidableEq V] (gate : BinaryCircuit.Cnot V)
    (phase : ZMod 2 → ℂ) (mask x : V → ZMod 2) :
    phase (mask ⬝ᵥ (gate.parity *ᵥ x)) = phase ((gate.parityᵀ *ᵥ mask) ⬝ᵥ x) :=
  ParityPhase20.cnot_pullback_phase gate phase mask x

example :
    (∫ θ in -Real.pi..Real.pi, Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
  PlateauZx22.positive_phase_integral

example :
    (∫ θ in -Real.pi..Real.pi, Complex.exp (-((θ : ℂ) * Complex.I))) = 0 :=
  PlateauZx22.negative_phase_integral

example {θ a b c d : ℝ} (hs : Real.sin θ ≠ 0)
    (pos : a + b * Real.sin θ = c + d * Real.sin θ)
    (neg : a + b * Real.sin (-θ) = c + d * Real.sin (-θ)) : b = d :=
  (ParamEquiv24.reflection_determines_coefficients hs pos neg).2

example {J : Type} [Fintype J] [Nonempty J] (paths : J → ℂ)
    (unitPaths : ∀ j, ‖paths j‖ ≤ 1) : ‖(∑ j, paths j) / (Fintype.card J : ℂ)‖ ≤ 1 :=
  FewBasis17.norm_uniform_path_average_le paths unitPaths
