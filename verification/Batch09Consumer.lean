module

import QatlibQuantumCircuits.Papers.AdaptiveComp22.FidelityGap
import QatlibQuantumCircuits.Papers.ChannelSk13.DilationError
import QatlibQuantumCircuits.Papers.DirtyT18.DirtyLinear
import QatlibQuantumCircuits.Papers.EigenLogic17.SpectralInterpolation
import QatlibQuantumCircuits.Papers.HOpt23.RankTelescope
import QatlibQuantumCircuits.Papers.IsingBraid25.UnitarityDefect
import QatlibQuantumCircuits.Papers.NonCliffRL25.CurriculumReturn
import QatlibQuantumCircuits.Papers.RandomSynth23.ParameterCounts

open QatlibQuantumCircuits
open scoped BigOperators

example (dimension : ℝ) (phase : ℂ) (positive : 0 < dimension) :
    AdaptiveComp22.frobeniusFidelity dimension phase ≤
      AdaptiveComp22.averageFidelity dimension phase :=
  AdaptiveComp22.frobeniusFidelity_le dimension phase positive

example {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A]
    (u v state : A) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : ‖state‖ ≤ 1) :
    ‖u * state * star u - v * state * star v‖ ≤ 2 * ‖u - v‖ :=
  ChannelSk13.conjugation_error_le u v state hu hv hs

example {I O : Type*} (transform : (I → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2))
    (input dirty : I → ZMod 2) (out : O → ZMod 2) :
    out + transform (input + dirty) + transform dirty = out + transform input :=
  DirtyT18.dirty_accumulate transform input dirty out

example {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] (spectrum : ι → F)
    (distinct : Function.Injective spectrum) (label : ι → F) :
    EigenLogic17.spectralEval spectrum (Lagrange.interpolate Finset.univ spectrum label) =
      Matrix.diagonal label :=
  EigenLogic17.interpolate_logical_values spectrum distinct label

example (rank : ℕ → ℕ) (charge : ℕ → Bool) (steps : ℕ)
    (transitions : ∀ i < steps, rank i = (if charge i then 1 else 0) + rank (i + 1))
    (done : rank steps = 0) :
    (∑ i ∈ Finset.range steps, if charge i then 1 else 0) = rank 0 :=
  HOpt23.count_eq_initial_rank rank charge steps transitions done

example (block : Matrix (Fin 4) (Fin 4) ℂ) : 0 ≤ (IsingBraid25.unitarityDefect block).re :=
  IsingBraid25.unitarityDefect_nonneg block

example : NonCliffRL25.episodeReturn 7 0 false < NonCliffRL25.episodeReturn 7 6 true :=
  NonCliffRL25.success_outscores_failure 7 6 0 (by decide) (by decide)

example (qubits gates : ℕ)
    (h : RandomSynth23.unitaryRequirement qubits ≤ 6 * gates) :
    (RandomSynth23.unitaryRequirement qubits + 5) / 6 ≤ gates :=
  (RandomSynth23.parameter_thresholds qubits gates).2.2.2.1 h
