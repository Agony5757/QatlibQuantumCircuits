module

import QatlibQuantumCircuits.Papers.AlgebraicZx23.RowSwitch
import QatlibQuantumCircuits.Papers.PhaseGrid26.ExactGridFusion
import QatlibQuantumCircuits.Papers.CausalOpt24.InducedCausalFlow
import QatlibQuantumCircuits.Papers.TriangleSpeed23.StarExpansion
import QatlibQuantumCircuits.Papers.DesignTools23.WeightedPaths
import QatlibQuantumCircuits.Papers.SymbolicVer20.BooleanMatrixExpressions
import QatlibQuantumCircuits.Papers.HybridBridge25.CoherentBranchRetention
import QatlibQuantumCircuits.Papers.RlGates25.RewardSelection

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example {X Y Z : Type} [DecidableEq X] [Fintype Y] (a b : X)
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) :
    AlgebraicZx23.switchRows a b (A * B) = AlgebraicZx23.switchRows a b A * B :=
  AlgebraicZx23.switch_rows_mul a b A B

example : PhaseGrid26.turn 6 (PhaseGrid26.liftIndex 2 6 1) = PhaseGrid26.turn 2 1 :=
  PhaseGrid26.turn_lift_index (by decide) (by decide) (by decide) 1

example {V : Type} [PartialOrder V] {G : SimpleGraph V}
    {active : Set V} {successor : V → V} (h : CausalOpt24.CausalConditions G active successor)
    (region : Set V) :
    CausalOpt24.CausalConditions (G.induce region)
      {u : region | (u : V) ∈ active ∧ successor u ∈ region}
      (CausalOpt24.restrictSuccessor region successor) :=
  CausalOpt24.induced_causal_conditions h region

example : TriangleSpeed23.starEdge 1 1 = 0 := by
  rw [TriangleSpeed23.star_two_terms]
  norm_num [NearOptimal18.walsh]

example (root : ℂ) :
    DesignTools23.pathValue root (fun _ => 1) (fun x y => if x = y then 1 else 0) true false = 0 := by
  simpa using DesignTools23.bell_path_values root true false

example {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype Y]
    (A : I → Matrix X Y ℂ) (B : J → Matrix Y Z ℂ) (f : I → Bool) (g : J → Bool) :
    (∑ i, SymbolicVer20.select (f i) (A i)) * (∑ j, SymbolicVer20.select (g j) (B j)) =
      ∑ ij : I × J, SymbolicVer20.select (f ij.1 && g ij.2) (A ij.1 * B ij.2) :=
  SymbolicVer20.multiply_expressions A B f g

example {X : Type} [Fintype X] (U : Bool → Matrix X X ℂ)
    (ρ : Matrix (Bool × X) (Bool × X) ℂ) :
    HybridBridge25.dephase (NonUnitary21.controlled U * ρ * (NonUnitary21.controlled U)ᴴ) =
      NonUnitary21.controlled U * HybridBridge25.dephase ρ * (NonUnitary21.controlled U)ᴴ :=
  HybridBridge25.controlled_dephase U ρ

example (initial : ℕ) (costs : List ℕ) (cost : ℕ) (h : cost ∈ costs) :
    RlGates25.incumbent initial costs ≤ cost :=
  RlGates25.incumbent_le_seen initial costs cost (List.mem_cons_of_mem _ h)
