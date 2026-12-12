module

import QatlibQuantumCircuits.Papers.AlgZx21.AlgebraicFusion
import QatlibQuantumCircuits.Papers.CyclotomicZx17.CyclotomicProduct
import QatlibQuantumCircuits.Papers.Ddmf08.EdgeNormalize
import QatlibQuantumCircuits.Papers.FaultZx26.WeightedFaults
import QatlibQuantumCircuits.Papers.GroverEquiv24.BooleanMiter
import QatlibQuantumCircuits.Papers.SeqEquiv22.BasisWords
import QatlibQuantumCircuits.Papers.SymTdd23.LocalFactors
import QatlibQuantumCircuits.Papers.ZxDb25.ZRewrite

open QatlibQuantumCircuits
open scoped BigOperators

example (a b : ℂ) : Zx.fromWire 0 b * Zx.toWire 0 a = Zx.green 0 0 (a * b) :=
  AlgZx21.algebraic_fusion 0 0 a b

example {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} {ζ : K} (primitive : IsPrimitiveRoot ζ n) (positive : 0 < n) (phase : K) :
    (∏ k ∈ Finset.range n, (1 + phase * ζ ^ k)) = 1 - (-phase) ^ n :=
  CyclotomicZx17.phase_product primitive positive phase

example {Input Output : Type*} (before : Matrix Bool Input ℂ) (after : Matrix Output Bool ℂ) :
    after * Zx.wire (Complex.exp 0) * before = after * before :=
  ZxDb25.remove_identity before after

example {K : Type*} [Field K] [DecidableEq K] (scale low high : K)
    (support : scale = 0 → low = 0 ∧ high = 0) :
    let (factor, left, right) := SymTdd23.normalize low high
    SymTdd23.normalize (scale * low) (scale * high) = (scale * factor, left, right) :=
  SymTdd23.normalize_scale_of_support scale low high support

example {G : Type*} [Group G] (incoming low high lowTail highTail : G) (bit : Bool) :
    Ddmf08.evaluateNode (incoming * low) 1 (low⁻¹ * high) lowTail highTail bit =
      Ddmf08.evaluateNode incoming low high lowTail highTail bit :=
  Ddmf08.normalize_node incoming low high lowTail highTail bit

example {R I : Type*} [CommSemiring R] [Finite I]
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {O : Type*} [AddCommMonoid O] [Module R O] {J : I → Type*}
    (basis : ∀ i, Module.Basis (J i) R (M i)) (left right : MultilinearMap R M O)
    (h : ∀ word : ∀ i, J i, left (fun i => basis i (word i)) =
      right (fun i => basis i (word i))) : left = right :=
  (SeqEquiv22.responses_eq_iff_basis_words basis left right).2 h

example {Input Output : Type*} [Fintype Output] (left right : Input → Output → Bool) :
    (∀ x, GroverEquiv24.miter left right x = false) ↔ left = right :=
  GroverEquiv24.miter_false_iff left right

example {Effect : Type*} [Zero Effect] {limit : ℕ} {a b c : FaultZx26.FaultModel Effect}
    (h₁ : FaultZx26.BoundedBy limit a b) (h₂ : FaultZx26.BoundedBy limit b c) :
    FaultZx26.BoundedBy limit a c :=
  FaultZx26.boundedBy_trans h₁ h₂
