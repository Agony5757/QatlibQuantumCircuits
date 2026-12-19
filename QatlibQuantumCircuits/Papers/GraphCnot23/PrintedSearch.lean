module

public import QatlibQuantumCircuits.Papers.GraphCnot23.EdgeWords
import Mathlib.Data.List.Basic

/-!
# Boundary cases for the printed placement and matching algorithms

Chen et al., arXiv:2310.00592v2, Algorithms 1, 3 and 4. These witnesses
concern the printed initialization, loop bounds and tree names. The connectivity
invariant and the uniqueness of the matching set are separate results.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open BinaryCircuit SimpleGraph

/-- In the four-wire star, deleting leaf 1 without recording it makes the
next Hamiltonian finish cover only three wires. There was no Hamiltonian
path before this deletion. -/
theorem missing_initial_assignment :
    let G := SimpleGraph.fromRel (fun x _ : Fin 4 => x = 0)
    let all : Finset (Fin 4) := Finset.univ
    G.Connected ∧ (¬ ∃ l, PathOrder G all l) ∧
      Linked G (all.erase 1) ∧ PathOrder G (all.erase 1) [2, 0, 3] ∧
      ∀ l, PathOrder G (all.erase 1) l → 1 ∉ l ∧ l.length = 3 := by
  intro G all
  have edge (x y : Fin 4) : G.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0) := by
    simp [G, SimpleGraph.fromRel]
  have path : PathOrder G (all.erase 1) [2, 0, 3] := by
    refine ⟨by decide, by decide, ?_⟩
    simp only [List.isChain_cons_cons, edge, List.isChain_singleton, and_true]
    decide
  refine ⟨?_, ?_, ?_, path, ?_⟩
  · apply Connected.of_isUniversal (v := 0)
    intro x hx
    exact (edge _ _).mpr ⟨hx, Or.inl rfl⟩
  · rintro ⟨l, nd, he, chain⟩
    have len : l.length = 4 := by rw [← List.toFinset_card_of_nodup nd, he]; decide
    obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp len
    have first := (edge a b).mp (List.isChain_cons_cons.mp chain).1
    have last := (edge c d).mp
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp chain).2).2).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at nd
    grind
  · rw [← path.2.1]
    exact path_suffix path.2.2 0
  · rintro l ⟨nd, he, _⟩
    rw [← List.mem_toFinset, ← List.toFinset_card_of_nodup nd, he]
    decide

/-- At pivot 2 of four zero-based rows, the only matching selection is
the singleton {3}. Searching distinct-row permutations of length at least
the pivot index skips it, even if the pivot itself is admitted as a candidate. -/
theorem missing_short_match :
    ∃ M : Matrix (Fin 4) (Fin 4) (ZMod 2), IsUnit M ∧
      Isolated M {2, 3} ∧ UnitColumn M 2 ∧
      M 3 = M 2 + (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 2 ∧
      ∀ S : Finset (Fin 4), 2 ≤ S.card →
        (∑ j ∈ S, M j) ≠ M 2 + (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 2 := by
  let g : Cnot (Fin 4) := ⟨3, 2, by decide⟩
  let M := g.parity
  have inv : IsUnit M := ⟨⟨M, M, g.parity_sq, g.parity_sq⟩, rfl⟩
  have match3 : M 3 = M 2 + (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 2 := by
    funext j
    revert j
    change ∀ j, M 3 j = M 2 j + (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 2 j
    decide
  refine ⟨M, inv, ?_, ?_, match3, ?_⟩
  · intro j hj
    constructor
    · funext k
      have h : j ≠ 2 := fun e => hj (by simp [e])
      simp [M, g, Cnot.parity, Matrix.transvection, h.symm]
    · intro k
      have h : j ≠ 3 := fun e => hj (by simp [e])
      simp [M, g, Cnot.parity, Matrix.transvection, h.symm]
  · intro j
    simp [M, g, Cnot.parity, Matrix.transvection]
  · intro S hcard he
    have eq : S = {3} := row_sum_injective inv (by
      change (∑ j ∈ S, M j) = ∑ j ∈ ({3} : Finset (Fin 4)), M j
      exact (he.trans match3.symm).trans (Finset.sum_singleton (fun j => M j) (3 : Fin 4)).symm)
    rw [eq, Finset.card_singleton] at hcard
    omega

/-- A cleared column can have a singleton tree even when the pivot row needs
a second vertex. Reusing this tree for both row sweeps in Algorithm 4 cannot
change the pivot row, even on a fully connected pair of wires. -/
theorem stale_column_tree :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2), IsUnit M ∧ UnitColumn M 0 ∧
      M 1 = M 0 + (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 ∧
      ∀ gs : List (Cnot (Fin 2)), OnEdges ⊤ {0} gs →
        (circuitParity gs * M) 0 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 := by
  let g : Cnot (Fin 2) := ⟨1, 0, by decide⟩
  let M := g.parity
  refine ⟨M, ⟨⟨M, M, g.parity_sq, g.parity_sq⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro j
    simp [M, g, Cnot.parity, Matrix.transvection]
  · funext j
    revert j
    change ∀ j, M 1 j = M 0 j + (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 j
    decide
  · intro gs h
    cases gs with
    | nil =>
      rw [show circuitParity ([] : List (Cnot (Fin 2))) = 1 by simp [circuitParity], one_mul]
      intro eq
      have bad : M 0 1 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 := by decide
      exact bad (congrFun eq 1)
    | cons f l =>
      obtain ⟨hc, ht, _⟩ := h f (by simp)
      exact (f.distinct ((Finset.mem_singleton.mp hc).trans
        (Finset.mem_singleton.mp ht).symm)).elim

end QatlibQuantumCircuits.GraphCnot23
