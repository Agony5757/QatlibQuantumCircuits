module

import QatlibQuantumCircuits.Papers.RealRb18.TransposeSectors
import QatlibQuantumCircuits.Papers.PartialRb22.ThreeDecayModes
import QatlibQuantumCircuits.Papers.UnitarityRb19.TraceSquareBound
import QatlibQuantumCircuits.Papers.LeakageModel25.RetainedPopulation
import QatlibQuantumCircuits.Papers.CycleBench19.TwoLengthRatio
import QatlibQuantumCircuits.Papers.CoherentRb21.AverageBranch
import QatlibQuantumCircuits.Papers.QuditInter24.PermutedDiagonals
import QatlibQuantumCircuits.Papers.QutritRb20.PopulationContrast

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example {V : Type} [Fintype V] (A : Matrix V V ℂ) :
    (RealRb18.antisymmetricPart A).trace = 0 :=
  RealRb18.antisymmetric_trace_zero A

example (x y : ℝ) :
    PartialRb22.iteration x y *ᵥ ![3, 3, -2] =
      ((5 * x + 5 * y - 2) / 3) • (![3, 3, -2] : Fin 3 → ℝ) :=
  PartialRb22.symmetric_mode x y

example {V : Type} [Fintype V] [Nonempty V] (A : Matrix V V ℝ) :
    (A.trace / (Fintype.card V : ℝ)) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) / (Fintype.card V : ℝ) :=
  UnitarityRb19.normalized_trace_sq_le A

example (d r t : ℝ) (n : ℕ) (hd : d ≠ 0) (ht : t ≠ 0) :
    ((d - 1) / d * r ^ n + t ^ n / d) / t ^ n =
      (d - 1) / d * (r / t) ^ n + 1 / d :=
  LeakageModel25.postselected_survival d r t n hd ht

example (f scale : ℝ) (short extra : ℕ) (h : scale * f ^ short ≠ 0) :
    (scale * f ^ (short + extra)) / (scale * f ^ short) = f ^ extra :=
  CycleBench19.constant_cycle_ratio f scale short extra h

example {I : Type} [Fintype I] (a : I → ℂ) :
    CoherentRb21.branchAmplitude a * star (CoherentRb21.branchAmplitude a) =
      (Fintype.card I : ℂ)⁻¹ ^ 2 * ∑ i, ∑ j, a i * star (a j) :=
  CoherentRb21.coherent_branch_pairs a

example {V : Type} (p a : V → ℂ) (s : V ≃ V) :
    QuditInter24.phasedPermutation (fun _ => 1) s
      (QuditInter24.phasedPermutation p (Equiv.refl V)
        (QuditInter24.phasedPermutation (fun _ => 1) s.symm a)) = fun i => p (s.symm i) * a i :=
  QuditInter24.permute_diagonal p a s

example {ω : ℂ} (hc : ω ^ 3 = 1) (h₁ : ω ≠ 1) (a : ℂ) :
    QutritRb20.phaseContrast ω a a a = 0 :=
  QutritRb20.uniform_phase_contrast_zero hc h₁ a
