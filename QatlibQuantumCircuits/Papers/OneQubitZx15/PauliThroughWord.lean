module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Propagating Pauli phases through a sequence of normal-form syllables

Backens, arXiv:1412.8553v1, Lemma 4. The global propagation step
iterates the local rule of Lemma 3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OneQubitZx15

/-- A local rule that moves an admissible correction through a single
syllable, possibly changing both, propagates through any syllable word. -/
theorem move_correction_through_word {G : Type*} [Monoid G]
    (correction syllable : G → Prop)
    (localMove : ∀ p v, correction p → syllable v →
      ∃ v' p', syllable v' ∧ correction p' ∧ p * v = v' * p')
    (word : List G) (valid : ∀ v ∈ word, syllable v) (p : G) (legal : correction p) :
    ∃ (word' : List G) (p' : G), word'.length = word.length ∧ (∀ v ∈ word', syllable v) ∧
      correction p' ∧ p * word.prod = word'.prod * p' := by
  induction word generalizing p with
  | nil =>
      exact ⟨[], p, rfl, by simp, legal, by simp⟩
  | cons v tail ih =>
      obtain ⟨v', q, validV, legalQ, move⟩ := localMove p v legal (valid v (by simp))
      obtain ⟨tail', p', lengthEq, validTail, legalP, rest⟩ :=
        ih (fun elem member => valid elem (List.mem_cons_of_mem _ member)) q legalQ
      refine ⟨v' :: tail', p', by simp [lengthEq], ?_, legalP, ?_⟩
      · intro elem member
        rcases List.mem_cons.mp member with same | inside
        · exact same.symm ▸ validV
        · exact validTail elem inside
      · simp only [List.prod_cons]
        calc
          p * (v * tail.prod) = (p * v) * tail.prod := (mul_assoc _ _ _).symm
          _ = v' * (q * tail.prod) := by rw [move, mul_assoc]
          _ = (v' * tail'.prod) * p' := by rw [rest, mul_assoc]

end QatlibQuantumCircuits.OneQubitZx15
