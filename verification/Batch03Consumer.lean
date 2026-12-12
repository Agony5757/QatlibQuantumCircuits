module

import Mathlib.Algebra.Field.ZMod
import QatlibQuantumCircuits.Papers.DecodeCnot22.IntegerSyndrome
import QatlibQuantumCircuits.Papers.ExactSingle12.EntryRing
import QatlibQuantumCircuits.Papers.NoisyCnot24.PathCost
import QatlibQuantumCircuits.Papers.ParallelSynth16.ExactClaw
import QatlibQuantumCircuits.Papers.ParityComplex17.DyadicCoefficients
import QatlibQuantumCircuits.Papers.Perceptron22.ThresholdOracle
import QatlibQuantumCircuits.Papers.PrimeAffine26.AffineSemantics
import QatlibQuantumCircuits.Papers.TwoQExact26.CountParity

open QatlibQuantumCircuits
open scoped Matrix

example {R : Type*} [Ring R] (S : Subring R) {a i : R} (ha : a ∈ S) (hi : i ∈ S) :
    (([ExactSingle12.Gate.hadamard, .piOverFour, .hadamard].map
        (ExactSingle12.gateMatrix a i)).prod) 1 0 ∈ S :=
  ExactSingle12.word_entries S ha hi _ _ _

example (α q : ℝ) (h : 0 < α * q) :
    ¬ (NoisyCnot24.pathCost α ([] ++ [q]) ≤ NoisyCnot24.pathCost α [] ∧
       NoisyCnot24.pathCost α ([] ++ [q]) ≤ NoisyCnot24.pathCost α []) :=
  NoisyCnot24.no_opposite_crossing (by simp) (by simp) h

example (i : Fin 4 → ℤ) (w : Fin 6 → ℤ) (h : 7 ≤ Perceptron22.output i w) :
    Perceptron22.thresholdOracle i w 7 (0, (0 : ZMod 2)) = (0, 1) := by
  rw [Perceptron22.oracle_clean]
  simp [h]

example (k : (Fin 3 → ZMod 2) → ℤ) (y : Fin 3 → ZMod 2) :
    ∃ z : ℤ, (-2 * ParityComplex17.walshCoefficient k y) * 2 ^ 3 = z :=
  ParityComplex17.parity_dyadic k y

example (g : Multiplicative (ZMod 2)) (h : g = 1) :
    (([g, g].map (fun x => x.toAdd.val)).sum : ZMod 2) = 0 := by
  let eval : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) := id
  have agrees : ∀ s : Multiplicative (ZMod 2),
      (MonoidHom.id _ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) (eval s) =
        Multiplicative.ofAdd (s.toAdd.val : ZMod 2) := by
    intro s
    simp [eval]
  simpa using TwoQExact26.collision_parity eval (fun s => s.toAdd.val)
    (MonoidHom.id _) agrees [g, g] [] (by simp [eval, h])

example (H : Matrix (Fin 2) (Fin 3) ℕ) (x : Fin 3 → ℕ)
    (zeroSyndrome : ∀ i, ((H *ᵥ x) i : ZMod 2) = 0) :
    ∃ t : Fin 2 → ℕ, ∀ i, (H *ᵥ x) i = 2 * t i := by
  simpa using (DecodeCnot22.syndrome_slack H x (fun _ => 0) (by decide)).mp
    (by simpa using zeroSyndrome)

example {G : Type*} [Group G] (a b c : G) :
    ParallelSynth16.run ([a, b, c].take 1) =
      (ParallelSynth16.run ([a, b, c].drop 1))⁻¹ * ParallelSynth16.run [a, b, c] :=
  ParallelSynth16.split_claw [a, b, c] 1

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

example (x y : ZMod 5) :
    PrimeAffine26.binomTwo (x + y) =
      PrimeAffine26.binomTwo x + PrimeAffine26.binomTwo y + x * y :=
  PrimeAffine26.binomTwo_add (by decide) x y
