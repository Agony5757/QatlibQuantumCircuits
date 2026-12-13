module

import QatlibQuantumCircuits.Papers.CycleSynth10.ThreeCycle
import QatlibQuantumCircuits.Papers.LocalAdder13.LeadingDepth
import QatlibQuantumCircuits.Papers.NoisyNetwork22.CornerCoherence
import QatlibQuantumCircuits.Papers.QramFilter25.OutputBranches
import QatlibQuantumCircuits.Papers.QramSurvey23.LightAddress
import QatlibQuantumCircuits.Papers.TeleportQram25.PhaseDerivative
import QatlibQuantumCircuits.Papers.TreePrepare25.AddressPartitions
import QatlibQuantumCircuits.Papers.UniversalGate13.PrefixToggle

open QatlibQuantumCircuits

example {I : Type} [DecidableEq I] (a b c x : I) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) x = CycleSynth10.cycle a b c x :=
  CycleSynth10.cycle_decomposition a b c x hab hbc hac

example (width oldOffset newOffset : ℝ) (h : 0 < width) (offset : newOffset ≤ oldOffset) :
    LocalAdder13.depth 92 newOffset width < LocalAdder13.depth 140 oldOffset width :=
  LocalAdder13.strict_improvement width oldOffset newOffset h offset

example (p q : ℂ) (m : Matrix Bool Bool ℂ) :
    NoisyNetwork22.dephase q (NoisyNetwork22.dephase p m) = NoisyNetwork22.dephase (q * p) m :=
  NoisyNetwork22.dephase_composition p q m

example (a : ℂ) : QramFilter25.outcomeAmplitudes a a = (a, 0) :=
  QramFilter25.matching_branches a

open scoped BigOperators

example {I : Type} (is : Finset I) (hi : is.Nonempty) (mass : I → ℝ) :
    ∃ i ∈ is, mass i ≤ (∑ j ∈ is, mass j) / is.card :=
  QramSurvey23.address_le_average is hi mass

example {I : Type} (s : I → I) (h : Function.Involutive s) (f : I → Bool) (x : I) :
    TeleportQram25.derivative s (TeleportQram25.derivative s f) x = false :=
  TeleportQram25.repeated_direction_zero s h f x

example (height s n : ℕ) (h : s < 2 ^ height) :
    TreePrepare25.address height s < TreePrepare25.address (height + 1) n :=
  TreePrepare25.lower_level_before height s n h

example (active : Bool) (input : List Bool) :
    UniversalGate13.decode active (UniversalGate13.encode active input) = input :=
  UniversalGate13.decode_encode active input
