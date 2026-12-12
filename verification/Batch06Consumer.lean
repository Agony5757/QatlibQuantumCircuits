module

import QatlibQuantumCircuits.Papers.Fallback14.ExpectedCost
import QatlibQuantumCircuits.Papers.InvFreeSk21.PauliTwirl
import QatlibQuantumCircuits.Papers.LearnSynth23.PhaseAnchor
import QatlibQuantumCircuits.Papers.QFlowNet26.Residual
import QatlibQuantumCircuits.Papers.Qsyn24.ComposeInverse
import QatlibQuantumCircuits.Papers.QuditGadget25.ModularParity
import QatlibQuantumCircuits.Papers.TopoAssem16.AlignedPins
import QatlibQuantumCircuits.Papers.TopoJunction13.PhaseCorrection

open QatlibQuantumCircuits
open scoped Matrix

example (A : Matrix (Fin 2) (Fin 2) ℂ) (h : Matrix.trace A = 0) :
    A + InvFreeSk21.pauliX * A * InvFreeSk21.pauliX +
      InvFreeSk21.pauliZ * A * InvFreeSk21.pauliZ +
      InvFreeSk21.pauliX * InvFreeSk21.pauliZ * A * InvFreeSk21.pauliZ * InvFreeSk21.pauliX = 0 :=
  InvFreeSk21.twirl_traceless A h

example (q c f : ℝ) (hq : q ≠ 1) :
    Fallback14.expectedCost q c f 4 = c / (1 - q) + q ^ 4 * (f - c / (1 - q)) :=
  Fallback14.expectedCost_closed q c f hq 4

example (r x : Fin 2 → ZMod 3) :
    r ⬝ᵥ (Matrix.transvection 1 0 2 *ᵥ x) =
      (Function.update r 0 (r 0 + 2 * r 1)) ⬝ᵥ x :=
  QuditGadget25.sum_transport 0 1 2 r x

example (a : Bool → Bool → ℂ) :
    TopoJunction13.outcomeSign true true * TopoJunction13.measured true a true false =
      a true true :=
  TopoJunction13.correct_junction true a true false

example (source : TopoAssem16.Pin) (i t : ℤ) :
    ∃ corner : TopoAssem16.Pin,
      source.j = corner.j ∧ source.t = corner.t ∧ corner.i = i ∧ corner.j = source.j :=
  TopoAssem16.aligned_two_segments source ⟨i, source.j, t⟩ rfl

example (U : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (hz : ‖z‖ = 1) (pivot : U 0 1 ≠ 0) :
    LearnSynth23.anchor (z • U) 0 1 = LearnSynth23.anchor U 0 1 :=
  LearnSynth23.anchor_invariant U hz 0 1 pivot

example {G : Type*} [Group G] (a b : G) :
    ([a, b] ++ Qsyn24.inverseWord [a, b]).prod = 1 :=
  (Qsyn24.equivalence_iff [a, b] [a, b]).2 rfl

example {G : Type*} [Group G] (target candidate gate : G)
    (h : QFlowNet26.residual target candidate * gate⁻¹ = 1) :
    target = gate * candidate := by
  apply (QFlowNet26.residual_one_iff target (gate * candidate)).1
  rw [QFlowNet26.residual_step, h]
