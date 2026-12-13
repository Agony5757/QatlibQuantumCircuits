module

import QatlibQuantumCircuits.Papers.ApproxAdder16.ReducedFidelity
import QatlibQuantumCircuits.Papers.CavityQram23.DualRailSwap
import QatlibQuantumCircuits.Papers.CayleySynth12.WordReachability
import QatlibQuantumCircuits.Papers.HybridQram23.BranchSchedule
import QatlibQuantumCircuits.Papers.NtcAdder08.RemoteCnot
import QatlibQuantumCircuits.Papers.OptToffoli24.DependencyCone
import QatlibQuantumCircuits.Papers.PolyQram24.AddressPolynomial
import QatlibQuantumCircuits.Papers.QramIntro23.AddressPath

open QatlibQuantumCircuits
open scoped BigOperators

example {R X : Type} [Fintype R] (ψ : R → X → ℂ) (x : X) :
    (ApproxAdder16.reduced ψ x x).re = ∑ r, Complex.normSq (ψ r x) :=
  ApproxAdder16.basis_fidelity ψ x

example (active a b : Bool) :
    CavityQram23.swapRails active (CavityQram23.encode a) (CavityQram23.encode b) =
      if active then (CavityQram23.encode b, CavityQram23.encode a)
      else (CavityQram23.encode a, CavityQram23.encode b) :=
  CavityQram23.swap_encoded active a b

example {G : Type} [Group G] (s : Set G) (n : ℕ) (a u v : G) :
    CayleySynth12.reaches s n (a * u) (a * v) ↔ CayleySynth12.reaches s n u v :=
  CayleySynth12.reaches_translate s n a u v

example {H L : Type} [DecidableEq H] (table : H → L → Bool) (selected : H) (i : L)
    (s : List H) (bus : Bool) (h₁ : s.Nodup) (h₂ : selected ∈ s) :
    HybridQram23.runStages table selected i s bus = Bool.xor bus (table selected i) :=
  HybridQram23.present_branch_once table selected i s bus h₁ h₂

example (a b c : Bool) : NtcAdder08.chain (a, b, c) = (a, b, Bool.xor c a) :=
  NtcAdder08.chain_eq_remote a b c

example (tree : OptToffoli24.Cone) : tree.inputs ≤ 2 ^ tree.depth :=
  OptToffoli24.inputs_le_two_pow_depth tree

example {I : Type} [Fintype I] [DecidableEq I] (val : (I → Bool) → ZMod 2) (x : I → Bool) :
    (∑ b : I → Bool, val b * PolyQram24.addressEval b x) = val x :=
  PolyQram24.evaluate_table val x

example (left right : List Bool) (h₁ : left.length = right.length)
    (h₂ : QramIntro23.routeIndex left = QramIntro23.routeIndex right) : left = right :=
  QramIntro23.route_injective_same_width left right h₁ h₂
