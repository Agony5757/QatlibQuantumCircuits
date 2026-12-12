module

import QatlibQuantumCircuits.Papers.PhaseFreeCss22.SubspaceState
import QatlibQuantumCircuits.Papers.SpiderNest21.ParityExpansion
import QatlibQuantumCircuits.Papers.RationalZx18.CyclotomicProduct
import QatlibQuantumCircuits.Papers.IsingZx23.SingleQubitBraid
import QatlibQuantumCircuits.Papers.BraidedComp20.TwoTargetCnot
import QatlibQuantumCircuits.Papers.OptCut24.SpiderExpansion
import QatlibQuantumCircuits.Papers.ZxPrecontract23.LeafAbsorption
import QatlibQuantumCircuits.Papers.ParamRewrite25.PolarObstruction

open QatlibQuantumCircuits
open scoped Matrix BigOperators

example {V : Type} [Fintype V] (S : Submodule (ZMod 2) (V → ZMod 2)) (a b : V → ZMod 2)
    (ha : a ∈ S) (hb : ∀ x ∈ S, b ⬝ᵥ x = 0) :
    GraphicalCss23.xAction a (PhaseFreeCss22.subspaceState S) = PhaseFreeCss22.subspaceState S ∧
      GraphicalCss23.zAction b (PhaseFreeCss22.subspaceState S) = PhaseFreeCss22.subspaceState S :=
  ⟨(PhaseFreeCss22.shift_fixes_state_iff S a).mpr ha,
    (PhaseFreeCss22.phase_fixes_state_iff S b).mpr hb⟩

example {V : Type} (labels : Finset V) (bits : V → Bool)
    (h : Even (labels.filter (fun i => bits i = true)).card) :
    (∑ s ∈ labels.powerset, ∏ i ∈ s, (-2) * SpiderNest21.bitValue (bits i)) = 1 := by
  rw [← SpiderNest21.parity_subset_expansion, h.neg_one_pow]

example (phase : ℂ) :
    (∏ w ∈ Polynomial.nthRootsFinset 3 (1 : ℂ), (1 + w * phase)) = 1 + phase ^ 3 :=
  RationalZx18.odd_cyclotomic_phase_product 3 (by decide) phase

example :
    NearOptimal18.phaseZᴴ * NearOptimal18.phaseXᴴ * NearOptimal18.phaseZᴴ =
      NearOptimal18.phaseXᴴ * NearOptimal18.phaseZᴴ * NearOptimal18.phaseXᴴ :=
  IsingZx23.ising_yang_baxter

example {V : Type} [Fintype V] [DecidableEq V]
    (g h : BinaryCircuit.Cnot V) (same : g.control = h.control) (distinct : g.target ≠ h.target) :
    BinaryCircuit.circuitParity [g, h] = BinaryCircuit.circuitParity [h, g] := by
  simpa [BinaryCircuit.circuitParity] using BraidedComp20.two_target_commute g h same distinct

example (n m : ℕ) (phase : ℂ)
    (contract : Matrix (Fin m → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] ℂ) :
    contract (Zx.green n m phase) =
      contract (OptCut24.branch n m phase false) + contract (OptCut24.branch n m phase true) :=
  OptCut24.contract_spider_cut n m phase contract

example {R A B W : Type} [CommSemiring R] [Fintype A] [Fintype B]
    (core : A → B → W → R) (left : A → R) (right : B → R) (w : W) :
    (∑ a, (∑ b, core a b w * right b) * left a) =
      ∑ b, (∑ a, core a b w * left a) * right b :=
  ZxPrecontract23.absorb_two_leaves core left right w

example (shift : ℝ) :
    Set.range ParamRewrite25.transformedPhase ≠ {shift, shift + Real.pi} :=
  ParamRewrite25.transformed_not_polar shift
