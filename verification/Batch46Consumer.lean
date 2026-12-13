module

import QatlibQuantumCircuits.Papers.DepthSynth12.XorRestoration
import QatlibQuantumCircuits.Papers.GeneticAuto17.CodePhase
import QatlibQuantumCircuits.Papers.MinimumQram23.GroverRound
import QatlibQuantumCircuits.Papers.PebbleCompile15.ReversibleMove
import QatlibQuantumCircuits.Papers.QdcNetwork22.WeightedCosts
import QatlibQuantumCircuits.Papers.RotationSynth13.RotationComposition
import QatlibQuantumCircuits.Papers.RydbergRoute26.PolarizedPhase
import QatlibQuantumCircuits.Papers.WalshQram24.XorCharacters

open QatlibQuantumCircuits

example {I : Type} (f g : Equiv.Perm I) (h : Equiv.Perm.Disjoint f g) (x : I) :
    f (g x) = g (f x) :=
  DepthSynth12.disjoint_order f g h x

example (b : Bool) : GeneticAuto17.codeEncoder (GeneticAuto17.sourceLabel b) = (false, false, b) :=
  GeneticAuto17.code_labels b

example (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (MinimumQram23.step (Real.sqrt p) (Real.sqrt (1 - p))
      (Real.sqrt p) (Real.sqrt (1 - p))).1 ^ 2 = p * (3 - 4 * p) ^ 2 :=
  MinimumQram23.marked_probability p h₀ h₁

example {V : Type} [DecidableEq V] (node : V) (live : Finset V) :
    PebbleCompile15.toggle node (PebbleCompile15.toggle node live) = live :=
  PebbleCompile15.toggle_twice node live

example (wt ws wp t s p save ds dp : ℝ) :
    QdcNetwork22.cost wt ws wp (t - save) (s + ds) (p + dp) <
      QdcNetwork22.cost wt ws wp t s p ↔ ws * ds + wp * dp < wt * save :=
  QdcNetwork22.time_saving_cutover wt ws wp t s p save ds dp

example (a b : ℂ) :
    RotationSynth13.rotateX Real.pi (a, b) = (-Complex.I * b, -Complex.I * a) :=
  RotationSynth13.x_rotation_pi a b

example :
    RydbergRoute26.amplitudeFactors (Real.pi / 2) (Real.pi / 2) = (-1, 1) :=
  RydbergRoute26.tuned_factors

example {I : Type} (mask : Finset I) (a b : I → Bool) :
    WalshQram24.character mask (fun i => Bool.xor (a i) (b i)) =
      WalshQram24.character mask a * WalshQram24.character mask b :=
  WalshQram24.character_xor mask a b
