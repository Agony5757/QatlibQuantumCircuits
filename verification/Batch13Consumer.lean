module

import QatlibQuantumCircuits.Papers.AncillaBudget22.AncillaBudget
import QatlibQuantumCircuits.Papers.CompileTrade25.LatencyThreshold
import QatlibQuantumCircuits.Papers.DistribSynth25.ProbabilityRank
import QatlibQuantumCircuits.Papers.FibBraidSk25.BraidTraceCost
import QatlibQuantumCircuits.Papers.GateLimit21.BlockDefect
import QatlibQuantumCircuits.Papers.OptimalDepth21.LightConeCount
import QatlibQuantumCircuits.Papers.RedCard25.BracketCentralizer
import QatlibQuantumCircuits.Papers.Trasyn25.ControlPhase

open QatlibQuantumCircuits
open Matrix
open scoped BigOperators

example (overlap phase : ℂ) (unit : ‖phase‖ = 1) :
    FibBraidSk25.traceGap (overlap * phase) = FibBraidSk25.traceGap overlap :=
  FibBraidSk25.traceGap_mul_unit overlap phase unit

example (a b latency d₁ d₂ : ℝ) (shallower : d₁ < d₂) :
    CompileTrade25.time a latency d₁ ≤ CompileTrade25.time b latency d₂ ↔
      (a - b) / (d₂ - d₁) ≤ latency :=
  CompileTrade25.shallower_time_iff a b latency d₁ d₂ shallower

example {Wire : Type*} [Fintype Wire] [DecidableEq Wire]
    (gate : BinaryCircuit.Cnot Wire) (labels : Wire → ZMod 2) (phase : ZMod 2 → ℂ) :
    (gate.parity *ᵥ labels, phase ((gate.parity *ᵥ labels) gate.control)) =
      (gate.parity *ᵥ labels, phase (labels gate.control)) := by
  simpa using Trasyn25.control_phase_commutes gate labels phase 1

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (unitary : Matrix ι ι ℂ) (rightInverse : unitary * unitaryᴴ = 1)
    (a b : ℂ) (first : ι) :
    let cross := (a • unitary) * (b • unitary)ᴴ
    cross - cross first first • (1 : Matrix ι ι ℂ) = 0 :=
  GateLimit21.scalar_blocks_zero_defect unitary rightInverse a b first

example {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (left : Matrix X K ℂ) (right : Matrix K Y ℂ) (exchanged : ℕ)
    (labels : Fintype.card K ≤ 2 ^ exchanged) :
    (DistribSynth25.probabilities left right).rank ≤ 2 ^ (2 * exchanged) :=
  DistribSynth25.probability_rank_le_of_schmidt_bound left right exchanged labels

example (qubits m₁ m₂ : ℕ) (positive : 0 < qubits) (more : m₁ ≤ m₂) :
    AncillaBudget22.preparationBudget qubits m₂ ≤ AncillaBudget22.preparationBudget qubits m₁ :=
  AncillaBudget22.preparationBudget_antitone qubits positive more

example {RingType : Type*} [Ring RingType] (x y z : RingType)
    (hx : Commute x z) (hy : Commute y z) : Commute (x * y - y * x) z :=
  RedCard25.commute_bracket {z} x y (by simpa using hx) (by simpa using hy) z (Set.mem_singleton z)

example {Wire : Type*} [DecidableEq Wire]
    (cone : ℕ → Finset Wire) (preds : ℕ → Wire → Finset Wire)
    (step : ∀ level, cone (level + 1) = OptimalDepth21.predecessorLayer (preds level) (cone level))
    (two : ∀ level wire, (preds level wire).card ≤ 2) (depth : ℕ) :
    (∑ level ∈ Finset.range (depth + 1), (cone level).card) ≤
      2 ^ (depth + 1) * (cone 0).card :=
  OptimalDepth21.lightCone_total_card cone preds step two depth
