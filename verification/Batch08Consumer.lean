module

import QatlibQuantumCircuits.Papers.BeamSynth26.SuffixLength
import QatlibQuantumCircuits.Papers.BinaryDepth14.LayerDepth
import QatlibQuantumCircuits.Papers.CliffAgent24.GateCharge
import QatlibQuantumCircuits.Papers.CoherentStart22.PhaseRelaxation
import QatlibQuantumCircuits.Papers.HybridReward25.RewardDecay
import QatlibQuantumCircuits.Papers.IslandGa21.TraceObjective
import QatlibQuantumCircuits.Papers.SkExpand12.ProductError
import QatlibQuantumCircuits.Papers.SkIrrep17.FiniteTwirl

open scoped Matrix.Norms.Frobenius
open QatlibQuantumCircuits

example {Gate G : Type*} [Group G] (gate : Gate → G) (initial suffix : List Gate) (target : G)
    (h : BeamSynth26.evaluate gate suffix = (BeamSynth26.evaluate gate initial)⁻¹ * target) :
    BeamSynth26.evaluate gate (initial ++ suffix) = target :=
  (BeamSynth26.completes_iff gate initial suffix target).2 h

example {Row Col : Type*} [Fintype Row] [Fintype Col]
    {matrix : Matrix Row Col (ZMod 2)} {depth : ℕ}
    (slot : BinaryDepth14.Edge matrix → Fin depth) (h : BinaryDepth14.DisjointSlots slot)
    (column : Col) : Fintype.card {row : Row // matrix row column = 1} ≤ depth :=
  (BinaryDepth14.occupancy_le_depth slot h).2 column

example : CliffAgent24.gateReturn 7 < CliffAgent24.gateReturn 3 :=
  (CliffAgent24.gateReturn_lt_iff 7 3).2 (by decide)

example : CoherentStart22.controlledPhase (1 + 1) =
    CoherentStart22.controlledPhase 1 * CoherentStart22.controlledPhase 1 :=
  CoherentStart22.controlledPhase_add 1 1

example : HybridReward25.futureReward 14 < 1 :=
  (HybridReward25.futureReward_lt_one_iff 14).2 (by decide)

example : IslandGa21.traceFidelity 2 1 1 = 1 :=
  IslandGa21.traceFidelity_exact 2 1 (by simp)

example {n : ℕ} (u v x y : Matrix (Fin n) (Fin n) ℂ)
    (hv : v ∈ Matrix.unitaryGroup (Fin n) ℂ) (hx : x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (first : ‖u - x‖ ≤ 1) (second : ‖v - y‖ ≤ 2) :
    ‖u * v - x * y‖ ≤ 1 + 2 :=
  SkExpand12.product_error_budget u v x y hv hx first second

example {G A : Type*} [Group G] [Fintype G] [Semiring A]
    (representation : G →* Aˣ) (x : A) (g : G) :
    (representation g : A) * SkIrrep17.conjugateSum representation x =
      SkIrrep17.conjugateSum representation x * (representation g : A) :=
  SkIrrep17.conjugateSum_commutes representation x g
