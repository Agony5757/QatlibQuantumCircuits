module

public import QatlibQuantumCircuits.Papers.GraphCnot23.Pivot
import QatlibQuantumCircuits.Papers.GreedyCnot22.RowElimination
import Mathlib.Tactic.Ring

/-!
# Termination and gate bound for elimination on a connected architecture

Chen et al., arXiv:2310.00592v2, §§III–IV. Record the pivot boundaries so
that the smaller active graph and the two-sided isolation of previous
pivots are visible at each stage. The gate bound is for this construction,
independent of the classical time spent choosing trees and auxiliary rows.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open BinaryCircuit SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
local notation "Mat" => Matrix V V (ZMod 2)

/-- A layer-by-layer elimination trace. The active graph shrinks by one
vertex after each pivot, and the terminal matrix must be the identity. -/
inductive Elimination (G : SimpleGraph V) : List V → Mat → List (Cnot V) → Prop
  | done : Elimination G [] 1 []
  | pivot {i : V} {l : List V} {M : Mat} {us ws : List (Cnot V)}
      (edges : OnEdges G (i :: l).toFinset us)
      (bound : us.length ≤ 4 * l.length)
      (fixed : Isolated (circuitParity us * M) l.toFinset)
      (next : Elimination G l (circuitParity us * M) ws) :
      Elimination G (i :: l) M (us ++ ws)

/-- Any order with connected suffixes supports a complete adjacent elimination
of an invertible active block, including a prescribed Hamiltonian finish. -/
theorem eliminate_order {l : List V} (distinct : l.Nodup)
    (connected : ∀ k : ℕ, Linked G (l.drop k).toFinset)
    {M : Mat} (inv : IsUnit M) (fixed : Isolated M l.toFinset) :
    ∃ gs, Elimination G l M gs := by
  induction l generalizing M with
  | nil =>
    have he : M = 1 := by
      ext i j
      exact congrFun (fixed i (by simp)).1 j
    rw [he]
    exact ⟨[], .done⟩
  | cons i l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp distinct
    have h : Linked G (i :: l).toFinset := connected 0
    obtain ⟨us, edges, bound, step⟩ :=
      isolate_pivot h (show i ∈ (i :: l).toFinset by simp) inv fixed
    have erase : (i :: l).toFinset.erase i = l.toFinset := by
      rw [List.toFinset_cons, Finset.erase_insert (by simpa)]
    rw [erase] at step
    obtain ⟨ws, rest⟩ := ih hl (fun k => connected (k + 1)) ((word_unit us).mul inv) step
    rw [List.toFinset_card_of_nodup distinct, List.length_cons, Nat.add_sub_cancel] at bound
    exact ⟨_, .pivot edges bound step rest⟩

/-- The trace is a legal elimination word with an explicit quadratic CNOT bound. -/
theorem Elimination.correct {l : List V} {M : Mat} {gs : List (Cnot V)}
    (trace : Elimination G l M gs) :
    OnEdges G l.toFinset gs ∧ circuitParity gs * M = 1 ∧
      gs.length ≤ 2 * l.length * (l.length - 1) := by
  induction trace with
  | done => simp [OnEdges, circuitParity]
  | @pivot i l M us ws edges bound _ _ ih =>
    obtain ⟨legal, eq, cost⟩ := ih
    have sub : l.toFinset ⊆ (i :: l).toFinset := by
      rw [List.toFinset_cons]
      exact Finset.subset_insert _ _
    refine ⟨edges.append (legal.mono sub), ?_, ?_⟩
    · rw [circuitParity_append, mul_assoc, eq]
    · rw [List.length_append, List.length_cons]
      apply (Nat.add_le_add bound cost).trans
      cases l.length with
      | zero => simp
      | succ m =>
        rw [Nat.succ_sub_one, Nat.succ_sub_one]
        exact le_of_eq (by ring)

/-- A connected undirected architecture and an invertible input suffice.
Both the order and the gate sequence are constructed. Reversing the latter
synthesizes the input matrix, using at most 2n(n−1) adjacent CNOTs. -/
theorem graph_synthesis (h : G.Preconnected) (M : Mat) (inv : IsUnit M) :
    ∃ l gs, KeyOrder G Finset.univ l ∧ Elimination G l M gs ∧
      OnEdges G Finset.univ gs.reverse ∧ circuitParity gs.reverse = M ∧
      gs.length ≤ 2 * Fintype.card V * (Fintype.card V - 1) := by
  have conn : Linked G Finset.univ := by
    rw [Linked, Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).preconnected_iff.mpr h
  obtain ⟨l, order⟩ := key_order_exists conn
  obtain ⟨distinct, all, suffix⟩ := order.correct conn
  have fixed : Isolated M l.toFinset := by rw [all]; simp [Isolated]
  obtain ⟨gs, trace⟩ := eliminate_order distinct suffix inv fixed
  obtain ⟨edges, done, cost⟩ := trace.correct
  rw [all] at edges
  rw [← List.toFinset_card_of_nodup distinct, all, Finset.card_univ] at cost
  exact ⟨l, gs, order, trace, edges.reverse, GreedyCnot22.reverse_synthesizes gs M done, cost⟩

end QatlibQuantumCircuits.GraphCnot23
