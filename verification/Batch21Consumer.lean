module

import QatlibQuantumCircuits.Papers.ZxScalars15.StarScalar
import QatlibQuantumCircuits.Papers.NearOptimal18.HadamardEuler
import QatlibQuantumCircuits.Papers.TriangleZx19.TriangleComposition
import QatlibQuantumCircuits.Papers.QubitWidth24.CutBoundary
import QatlibQuantumCircuits.Papers.NoisyApprox25.TensorRealignment
import QatlibQuantumCircuits.Papers.QuantumModel21.PositiveSupport
import QatlibQuantumCircuits.Papers.NonlocalEq22.EntangledTransfer
import QatlibQuantumCircuits.Papers.DynamicGroup25.SubcircuitReplacement

open QatlibQuantumCircuits
open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius ComplexOrder

example : ZxScalars15.starScalar ^ 2 * ZxScalars15.closedSpider 0 ^ 2 = 1 :=
  ZxScalars15.cancel_scalar_powers 2

example :
    Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) •
      (NearOptimal18.phaseZ * NearOptimal18.phaseX * NearOptimal18.phaseZ) =
        NearOptimal18.hadamard :=
  NearOptimal18.hadamard_euler

example : TriangleZx19.triangle (1 : ℂ) * TriangleZx19.triangle (-1 : ℂ) = 1 :=
  TriangleZx19.triangle_inverse 1

example {V : Type} [Fintype V] (G : SimpleGraph V) (order : V → ℕ) (k : ℕ) :
    (QubitWidth24.cutEdges G (fun v => !decide (order v ≤ k))).card =
      (QubitWidth24.cutEdges G (fun v => decide (order v ≤ k))).card :=
  QubitWidth24.cut_size_swap_sides G _

example {A B : Type} [Fintype A] [Fintype B] (M N : Matrix (A × B) (A × B) ℂ) :
    ‖NoisyApprox25.realign M - NoisyApprox25.realign N‖ = ‖M - N‖ :=
  NoisyApprox25.realign_preserves_error M N

example {I V : Type} [Fintype V] (s : Finset I) (A : I → Matrix V V ℂ) (x : V → ℂ)
    (hA : ∀ i ∈ s, (A i).PosSemidef) (hx : (∑ i ∈ s, A i) *ᵥ x = 0) {j : I} (hj : j ∈ s) :
    A j *ᵥ x = 0 :=
  (QuantumModel21.positive_sum_kernel s A x hA).mp hx j hj

example {V : Type} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℂ) (hU : U * Uᴴ = 1) :
    (U.map (starRingEnd ℂ) ⊗ₖ U) *ᵥ Matrix.vec (1 : Matrix V V ℂ) =
      Matrix.vec (1 : Matrix V V ℂ) :=
  NonlocalEq22.conjugate_action_fixes_ket U hU

example {G M : Type} [Monoid M] (eval : G → M) (isTwoQubit : G → Bool)
    (pre old new post : List G)
    (hEq : DynamicGroup25.run eval new = DynamicGroup25.run eval old)
    (hCount : new.countP isTwoQubit ≤ old.countP isTwoQubit) :
    DynamicGroup25.run eval (pre ++ new ++ post) = DynamicGroup25.run eval (pre ++ old ++ post) ∧
      (pre ++ new ++ post).countP isTwoQubit ≤ (pre ++ old ++ post).countP isTwoQubit :=
  ⟨DynamicGroup25.replace_preserves_run eval pre old new post hEq,
    DynamicGroup25.replace_count_nonincreasing isTwoQubit pre old new post hCount⟩
