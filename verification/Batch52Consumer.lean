module

import QatlibQuantumCircuits.Papers.AngleCompile22.HiddenSignificand
import QatlibQuantumCircuits.Papers.ApproxCnot24.OmittedCarry
import QatlibQuantumCircuits.Papers.Compressed20.SupportGrowth
import QatlibQuantumCircuits.Papers.HeteroQram25.LayerSurvival
import QatlibQuantumCircuits.Papers.NftSynth13.FigureCascade
import QatlibQuantumCircuits.Papers.OrthVectors19.IntersectionMarker
import QatlibQuantumCircuits.Papers.ParityMemory15.LogicalBasis
import QatlibQuantumCircuits.Papers.ToffoliCost11.PeresAction

open QatlibQuantumCircuits

example (n w : ℕ) (h : w < 2 ^ n) : AngleCompile22.restoreLeading n w % 2 ^ n = w :=
  (AngleCompile22.hidden_bit_roundtrip n w h).2

example (a b c : Bool) : ApproxCnot24.approximate a b = ((a ^^ b) ^^ c) ↔ c = false :=
  ApproxCnot24.sum_bit_correct_iff a b c

example {A : Type} [DecidableEq A] (s : Finset A) (batches : List (Finset A)) (n : ℕ)
    (h : ∀ b ∈ batches, b.card ≤ n) :
    (Compressed20.possibleSupport s batches).card ≤ s.card + batches.length * n :=
  Compressed20.batched_support_bound s batches n h

example (errors : List ℝ) (h : ∀ e ∈ errors, 0 ≤ e ∧ e ≤ 1) :
    1 - errors.sum ≤ (errors.map fun x => 1 - x).prod :=
  HeteroQram25.finite_loss_bound errors h

example : NftSynth13.cascade false false true ≠ 6 :=
  NftSynth13.second_row_discrepancy.2

example {I : Type} (s : Finset I) (u v : I → Bool) :
    OrthVectors19.dot s u v = 0 ↔ ∀ i ∈ s, (u i && v i) = false :=
  OrthVectors19.dot_eq_zero_iff s u v

example (g e : ℂ) :
    ParityMemory15.decode (ParityMemory15.encode g e).1 (ParityMemory15.encode g e).2 = (g, e) :=
  ParityMemory15.restore_logical g e

example (a b c : Bool) :
    let p := ToffoliCost11.peres a b c
    ToffoliCost11.inversePeres p.1 p.2.1 p.2.2 = (a, b, c) :=
  ToffoliCost11.inverse_peres a b c
