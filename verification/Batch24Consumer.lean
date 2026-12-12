module

import QatlibQuantumCircuits.Papers.GraphCode24.CodewordOrthogonality
import QatlibQuantumCircuits.Papers.CliffordEq23.CnotPauliPropagation
import QatlibQuantumCircuits.Papers.StabDecomp21.PairedMagic
import QatlibQuantumCircuits.Papers.MultiPhase24.SubsetParities
import QatlibQuantumCircuits.Papers.AnalyticZx24.SpiderDerivative
import QatlibQuantumCircuits.Papers.CliffordSplit25.GreenPhasePartition
import QatlibQuantumCircuits.Papers.NonUnitary21.DeferredMeasurement
import QatlibQuantumCircuits.Papers.Barrier24.HybridInduction

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example {V : Type} [Fintype V] [DecidableEq V] (graphSign : (V → ZMod 2) → ZMod 2)
    {a b : V → ZMod 2} (h : a ≠ b) :
    (∑ x, (starRingEnd ℂ) (GraphCode24.codeword graphSign a x) * GraphCode24.codeword graphSign b x) = 0 :=
  GraphCode24.codewords_orthogonal graphSign h

example {V : Type} [Fintype V] [DecidableEq V] (g : BinaryCircuit.Cnot V)
    (a b : V → ZMod 2) (f : (V → ZMod 2) → ℂ) :
    CliffordEq23.cnotAction g (GraphicalCss23.xAction a f) =
      GraphicalCss23.xAction (g.parity *ᵥ a) (CliffordEq23.cnotAction g f) ∧
    CliffordEq23.cnotAction g (GraphicalCss23.zAction b f) =
      GraphicalCss23.zAction (g.parityᵀ *ᵥ b) (CliffordEq23.cnotAction g f) :=
  ⟨CliffordEq23.propagate_x g a f, CliffordEq23.propagate_z g b f⟩

example :
    StabDecomp21.magic false * StabDecomp21.magic true = CliffordZx18.omega / 2 := by
  simpa [StabDecomp21.evenBranch, StabDecomp21.oddBranch] using
    StabDecomp21.paired_magic_decomposition false true

example {V : Type} (S : Finset V) (h : S.Nonempty) :
    (∑ t ∈ S.powerset, (-1 : ℤ) ^ t.card * ((-1 : ℤ) ^ t.card - 1)) =
      (2 : ℤ) ^ S.card := by
  simpa [SpiderNest21.bitValue] using MultiPhase24.alternating_parity_sum S h (fun _ => true)

example {f : ℝ → ℝ} {df point : ℝ} (h : HasDerivAt f df point) :
    HasDerivAt (fun t => Zx.wire (Complex.exp (Complex.I * (f t : ℂ))) false true) 0 point := by
  simpa using AnalyticZx24.green_spider_entry_hasDerivAt h false true

example (isClifford : ℂ → Bool) (word : List ℂ) :
    (word.map Zx.wire).prod =
      ((word.filter isClifford).map Zx.wire).prod *
        ((word.filter (fun a => !isClifford a)).map Zx.wire).prod :=
  CliffordSplit25.partition_green_word isClifford word

example {X : Type} [Fintype X] (U : Bool → Matrix X X ℂ)
    (ρ : Matrix (Bool × X) (Bool × X) ℂ) :
    NonUnitary21.discardControl (NonUnitary21.controlled U * ρ * (NonUnitary21.controlled U)ᴴ) =
      ∑ c, U c * NonUnitary21.branch ρ c * (U c)ᴴ :=
  NonUnitary21.deferred_control_eq_branches U ρ

example (values : ℕ → ℝ) (k : ℕ) (hk : 0 < k) (drift : ℝ) (hd : 0 ≤ drift)
    (initial : values 0 ≤ 0) (oneStep : ∀ t, values (t + 1) ≤ values t + drift)
    (blockStep : ∀ q, values (k * (q + 1)) ≤ values (k * q)) (t : ℕ) :
    values t ≤ k * drift :=
  Barrier24.bounded_barrier_excursion values k hk drift hd initial oneStep blockStep t
