module

import QatlibQuantumCircuits.Papers.DecoheredZx25.DecoheredEntries
import QatlibQuantumCircuits.Papers.ExhaustZx25.BoundedRewrite
import QatlibQuantumCircuits.Papers.FastEquiv10.ReversibleMiter
import QatlibQuantumCircuits.Papers.Kindergarten21.BellYanking
import QatlibQuantumCircuits.Papers.OneQubitZx15.PauliThroughWord
import QatlibQuantumCircuits.Papers.RlZx24.NodeReward
import QatlibQuantumCircuits.Papers.StabThesis16.ScalarNormalForm
import QatlibQuantumCircuits.Papers.ZxFlow26.WebComposition

open QatlibQuantumCircuits Matrix
open scoped BigOperators

example (r r' : ℤ) (s s' : Fin 8)
    (h : StabThesis16.scalarForm r s = StabThesis16.scalarForm r' s') :
    (r, s) = (r', s') :=
  StabThesis16.scalarForm_injective h

example {G : Type*} [Monoid G] (correction syllable : G → Prop)
    (localMove : ∀ p v, correction p → syllable v →
      ∃ v' p', syllable v' ∧ correction p' ∧ p * v = v' * p')
    (word : List G) (valid : ∀ v ∈ word, syllable v) (p : G) (legal : correction p) :
    ∃ (out : List G) (p' : G), out.length = word.length ∧ p * word.prod = out.prod * p' := by
  obtain ⟨out, p', sameLength, _, _, sameProduct⟩ :=
    OneQubitZx15.move_correction_through_word correction syllable localMove word valid p legal
  exact ⟨out, p', sameLength, sameProduct⟩

example : Kindergarten21.capWire * Kindergarten21.wireCup = (1 : Matrix Bool Bool ℂ) :=
  Kindergarten21.cap_cup_id

example {X Y : Type*} [Fintype X] [DecidableEq X] (operator : Matrix Y X ℂ) (x : X) (y : Y) :
    (operator * Matrix.single x x (1 : ℂ) * operatorᴴ) y y = (Complex.normSq (operator y x) : ℂ) :=
  DecoheredZx25.decohered_pure_entry operator x y

example : ZxFlow26.pauliYᵀ = -ZxFlow26.pauliY :=
  ZxFlow26.transpose_y_sign

example {Diagram Value : Type*} [DecidableEq Diagram]
    (next : Diagram → Finset Diagram) (semantics : Diagram → Value)
    (sound : ∀ d d', d' ∈ next d → semantics d' = semantics d)
    (start target : Diagram) (member : target ∈ ExhaustZx25.candidates next start 3) :
    semantics target = semantics start :=
  ExhaustZx25.candidates_preserve next semantics sound start 3 target member

example (size : ℕ → ℕ) (steps : ℕ) :
    (∑ i ∈ Finset.range steps, ((size i : ℤ) - size (i + 1))) = (size 0 : ℤ) - size steps :=
  RlZx24.node_reward_telescopes size steps

example {G : Type*} [Group G] (first second : G) :
    second⁻¹ * first = 1 ↔ first = second :=
  (FastEquiv10.reversible_miters_iff first second).2.1
