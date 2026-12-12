module

import QatlibQuantumCircuits.Papers.QutritEuler17.ProjectiveEuler
import QatlibQuantumCircuits.Papers.ShadedTangle19.TwoStateCrossing
import QatlibQuantumCircuits.Papers.UniversalZx17.LambdaComposition
import QatlibQuantumCircuits.Papers.VyZx22.ProportionalSemantics
import QatlibQuantumCircuits.Papers.GraphicalCss23.CssOrthogonality
import QatlibQuantumCircuits.Papers.RankWidth26.CutContractionBound
import QatlibQuantumCircuits.Papers.QuantumChip25.HadamardSubstitution
import QatlibQuantumCircuits.Papers.Quantify20.CancelAdjacentCnot

open QatlibQuantumCircuits
open scoped Matrix Kronecker BigOperators

example : VyZx22.Proportional (QutritEuler17.green * QutritEuler17.red * QutritEuler17.green)
    QutritStab18.hadamard :=
  ⟨1 + 2 * QutritStab18.omega ^ 2, QutritEuler17.euler_scalar_ne_zero, QutritEuler17.euler_matrix⟩

example (scale : ℂ) (h : ‖scale‖ = (Real.sqrt 2)⁻¹) (i j : Fin 2) :
    (ShadedTangle19.crossing scale)ᵀ = ShadedTangle19.crossing scale ∧
      ((ShadedTangle19.crossing scale)ᴴ * ShadedTangle19.crossing scale = 1) ∧
      ‖ShadedTangle19.crossing scale i j‖ = (Real.sqrt 2)⁻¹ :=
  ⟨ShadedTangle19.crossing_transpose scale, ShadedTangle19.crossing_gram scale h,
    (ShadedTangle19.crossing_flat scale i j).trans h⟩

example (a b c : ℂ) :
    (UniversalZx17.lambdaBox a * UniversalZx17.lambdaBox b) * UniversalZx17.lambdaBox c =
      UniversalZx17.lambdaBox ((a * b) * c) := by
  rw [UniversalZx17.lambda_mul, UniversalZx17.lambda_mul]

example {X Y Z W : Type} [Fintype Y]
    {A A' : Matrix Y X ℂ} {B B' : Matrix Z Y ℂ} (Wmat : Matrix W W ℂ)
    (hA : VyZx22.Proportional A A') (hB : VyZx22.Proportional B B') :
    VyZx22.Proportional ((B * A) ⊗ₖ Wmat) ((B' * A') ⊗ₖ Wmat) :=
  VyZx22.proportional_stack (VyZx22.proportional_compose hA hB)
    (VyZx22.proportional_equivalence.refl Wmat)

example {V I J : Type} [Fintype V] (G : Matrix I V (ZMod 2)) (H : Matrix J V (ZMod 2))
    (h : G * Hᵀ = 0) (i : I) (j : J) (f : (V → ZMod 2) → ℂ) :
    GraphicalCss23.xAction (G i) (GraphicalCss23.zAction (H j) f) =
      GraphicalCss23.zAction (H j) (GraphicalCss23.xAction (G i) f) :=
  (GraphicalCss23.css_orthogonality_iff G H).mp h i j f

example {V : Type} [Fintype V] (a b c : V → ℕ) (R : ℕ)
    (ha : ∀ v, a v ≤ R) (hb : ∀ v, b v ≤ R) :
    (∑ v, 2 ^ min (a v + b v) (min (a v + c v) (b v + c v))) ≤ Fintype.card V * 4 ^ R :=
  RankWidth26.contraction_work_bound _ R fun v => RankWidth26.trivalent_bound (ha v) (hb v)

example (a b : ℂ) :
    QuantumChip25.hadamardSub (QuantumChip25.hadamardSub (QuantumChip25.qubit a b)) =
      QuantumChip25.qubit (2 * a) (2 * b) :=
  QuantumChip25.hadamard_sub_twice a b

example {V : Type} [Fintype V] [DecidableEq V] (g : BinaryCircuit.Cnot V)
    (before after : List (BinaryCircuit.Cnot V)) :
    BinaryCircuit.circuitParity (before ++ [g, g] ++ after) =
      BinaryCircuit.circuitParity (before ++ after) ∧
      (before ++ [g, g] ++ after).length = (before ++ after).length + 2 :=
  ⟨Quantify20.cancel_adjacent_cnot g before after, Quantify20.cancel_adjacent_cnot_count g before after⟩
