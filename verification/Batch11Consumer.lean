module

import QatlibQuantumCircuits.Papers.CubicSk23.ShortCommutator
import QatlibQuantumCircuits.Papers.EnergySk20.TimeBound
import QatlibQuantumCircuits.Papers.FermionJw26.TwoOrbitalSigns
import QatlibQuantumCircuits.Papers.FlagSynth26.FlagParameters
import QatlibQuantumCircuits.Papers.MultiMode25.SignedColumns
import QatlibQuantumCircuits.Papers.Qfast21.PhaseAlignment
import QatlibQuantumCircuits.Papers.SatOracle21.ClauseRestoration
import QatlibQuantumCircuits.Papers.SynthSurvey24.ArchitectureCount

open QatlibQuantumCircuits
open scoped BigOperators

example {G : Type*} [Group G] (f g h : G) :
    (CubicSk23.higherCommutatorWord f g h).prod =
      CubicSk23.bracket (CubicSk23.bracket f g) (CubicSk23.bracket g h) :=
  CubicSk23.higherCommutatorWord_prod f g h

example (a b d t : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h : d ≤ a * Real.sqrt t + b * t) :
    ((Real.sqrt (a ^ 2 + 4 * b * d) - a) / (2 * b)) ^ 2 ≤ t :=
  EnergySk20.time_lower_bound a b d t ha hb hd ht h

example (input : FermionJw26.Occupation) :
    (FermionJw26.compose FermionJw26.createFirst FermionJw26.createSecond input).1 =
      -(FermionJw26.compose FermionJw26.createSecond FermionJw26.createFirst input).1 :=
  (FermionJw26.creation_anticommutes input).1

example (n : ℕ) : (∑ i ∈ Finset.range (2 ^ n), 2 * i) + 2 ^ n = 4 ^ n :=
  (FlagSynth26.qubit_parameter_split n).2

example {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (columns : ι → V) (coefficient : ι → ℝ) :
    (∑ i, (max (coefficient i) 0 • columns i +
      max (-coefficient i) 0 • (-columns i))) = ∑ i, coefficient i • columns i :=
  (MultiMode25.canonical_split columns coefficient).1

example (z : ℂ) : ∃ phase : ℂ, ‖phase‖ = 1 ∧ (z * phase).re = ‖z‖ :=
  Qfast21.exists_aligning_phase z

example {n : ℕ} (flags : Fin n → Bool) (target : Bool) :
    SatOracle21.query flags (fun _ => false) target =
      (fun _ => false, Bool.xor target (decide (∀ i, flags i = true))) :=
  SatOracle21.query_clean flags target

example {Gate : Type*} [Fintype Gate] (n m : ℕ) :
    Fintype.card (Fin n → Fin m → Gate) = Fintype.card Gate ^ (n * m) :=
  SynthSurvey24.architecture_card n m
