module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
import QatlibQuantumCircuits.Papers.GreedyCnot22.Termination
import QatlibQuantumCircuits.Papers.GraphCnot23.EdgeWords

/-!
# The duplicate-row estimate before Eq. (3)

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3, p. 9.
With five rows and two columns there may be fewer than four patterns.
The bound on duplicates does not follow from the size of the alphabet.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit

/-- Five unit lower triangular rows with two prefix patterns. -/
def repeatedBlock : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j => if i = j ∨ (2 ≤ i ∧ j = 0) then 1 else 0

/-- Four copies of the nonzero prefix 10 remain indistinguishable except
for the rows actually targeted. Even the unrestricted choice of a single
CNOT leaves a duplicate. Here 2² < 5 but 5 − 2² = 1. -/
theorem duplicate_bound_fails :
    (∀ i j, i < j → repeatedBlock i j = 0) ∧
    (∀ i, repeatedBlock i i = 1) ∧
    ∀ gs : List (Cnot (Fin 5)), gs.length ≤ 5 - 2^2 →
      ∃ i j : Fin 5, i ≠ j ∧
        (circuitParity gs * repeatedBlock) i 0 = 1 ∧
        (circuitParity gs * repeatedBlock) j 0 = 1 ∧
        (circuitParity gs * repeatedBlock) i 1 = 0 ∧
        (circuitParity gs * repeatedBlock) j 1 = 0 := by
  refine ⟨?_, by decide, ?_⟩
  · intro i j hij
    have hn : j ≠ 0 := by omega
    simp [repeatedBlock, hij.ne, hn]
  have untouched : ∀ k : Fin 5, ∃ i j : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      repeatedBlock i 0 = 1 ∧ repeatedBlock j 0 = 1 ∧
      repeatedBlock i 1 = 0 ∧ repeatedBlock j 1 = 0 := by decide
  intro gs h
  cases gs with
  | nil =>
    rw [show circuitParity ([] : List (Cnot (Fin 5))) = 1 by simp [circuitParity], one_mul]
    exact ⟨0, 2, by decide⟩
  | cons g gs =>
    have hn : gs = [] := by simpa using h
    subst gs
    obtain ⟨i, j, ne, hi, hj, eq⟩ := untouched g.target
    refine ⟨i, j, ne, ?_⟩
    rw [show circuitParity [g] = g.parity by simp [circuitParity], Cnot.parity_mul]
    simpa only [Matrix.updateRow_ne hi, Matrix.updateRow_ne hj] using eq

/-- The five-wire witness is a reversible map. In particular the repeated
two-bit patterns do not imply repetition of complete rows. -/
theorem repeatedBlock_unit : IsUnit repeatedBlock := by
  obtain ⟨upper, diag, _⟩ := duplicate_bound_fails
  obtain ⟨ops, tr⟩ := trace_exists (A := repeatedBlock) ⟨upper, diag⟩
  rw [← tr.correct.2]
  exact GraphCnot23.word_unit _

end QatlibQuantumCircuits.GreedyCnot22
