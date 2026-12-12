module

public import QatlibQuantumCircuits.Papers.ModelCount24.PauliCentralizer
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Involution of the graph-state Pauli stabilizer

Backens, arXiv:1307.7025v1, Definition 8. Each graph-state generator
flips its center and multiplies by the Z signs of its neighbors.
-/

@[expose] public section

namespace QatlibQuantumCircuits.StabilizerZx14

open scoped BigOperators

/-- Apply X at the center and Z at every neighbor on basis amplitudes. -/
noncomputable def graphAction {V : Type*} [DecidableEq V] [Fintype V]
    (graph : SimpleGraph V) (center : V) (state : (V → Bool) → ℂ)
    (label : V → Bool) : ℂ := by
  classical
  exact (∏ j ∈ Finset.univ.filter (graph.Adj center), ModelCount24.sign (label j)) * state (ModelCount24.flip center label)

/-- Applying the same graph-state generator twice restores every
amplitude. The center has no self-loop, so the intervening flip
leaves all the neighbor signs unchanged. -/
theorem graph_action_involutive {V : Type*} [DecidableEq V] [Fintype V]
    (graph : SimpleGraph V) (center : V) (state : (V → Bool) → ℂ) :
    graphAction graph center (graphAction graph center state) = state := by
  classical
  funext label
  have twice : ModelCount24.flip center (ModelCount24.flip center label) = label := by
    funext i
    by_cases same : i = center
    · subst i
      simp [ModelCount24.flip]
    · simp [ModelCount24.flip, same]
  let neighbors := Finset.univ.filter (graph.Adj center)
  have sameSign : (∏ j ∈ neighbors, ModelCount24.sign (ModelCount24.flip center label j)) =
      ∏ j ∈ neighbors, ModelCount24.sign (label j) := by
    apply Finset.prod_congr rfl
    intro j member
    have adjacent := (Finset.mem_filter.mp member).2
    have different : j ≠ center := fun equal => (graph.ne_of_adj adjacent) equal.symm
    simp [ModelCount24.flip, different]
  change (∏ j ∈ neighbors, ModelCount24.sign (label j)) *
      ((∏ j ∈ neighbors, ModelCount24.sign (ModelCount24.flip center label j)) * state (ModelCount24.flip center (ModelCount24.flip center label))) =
        state label
  rw [twice, sameSign, ← mul_assoc, ← Finset.prod_mul_distrib]
  have h : ∀ bit, ModelCount24.sign bit * ModelCount24.sign bit = 1 := by intro bit; cases bit <;> simp [ModelCount24.sign]
  simp [h]

private theorem prod_sign_flip {V : Type*} [DecidableEq V] (sites : Finset V)
    (vertex : V) (label : V → Bool) :
    (∏ j ∈ sites, ModelCount24.sign (ModelCount24.flip vertex label j)) =
      (if vertex ∈ sites then -1 else 1) * ∏ j ∈ sites, ModelCount24.sign (label j) := by
  by_cases member : vertex ∈ sites
  · rw [ite_eq_left member, ← Finset.prod_erase_mul sites _ member,
        ← Finset.prod_erase_mul sites (fun j => ModelCount24.sign (label j)) member]
    have same : (∏ j ∈ sites.erase vertex, ModelCount24.sign (ModelCount24.flip vertex label j)) =
        ∏ j ∈ sites.erase vertex, ModelCount24.sign (label j) := by
      apply Finset.prod_congr rfl
      intro j inErase
      simp [ModelCount24.flip, (Finset.mem_erase.mp inErase).1]
    rw [same]
    have opposite : ModelCount24.sign (ModelCount24.flip vertex label vertex) =
        -ModelCount24.sign (label vertex) := by
      simp only [ModelCount24.flip, Function.update_self]
      cases label vertex <;> simp [ModelCount24.sign]
    rw [opposite]
    ring
  · rw [ite_eq_right member, one_mul]
    apply Finset.prod_congr rfl
    intro j inSites
    have different : j ≠ vertex := fun eq => member (eq ▸ inSites)
    simp [ModelCount24.flip, different]

/-- Graph-state generators commute. If the two centers are adjacent,
each flip changes the other generator's phase by the same sign. -/
theorem graph_actions_commute {V : Type*} [DecidableEq V] [Fintype V]
    (graph : SimpleGraph V) (u v : V) (state : (V → Bool) → ℂ) :
    graphAction graph u (graphAction graph v state) = graphAction graph v (graphAction graph u state) := by
  classical
  funext label
  have flips : ModelCount24.flip v (ModelCount24.flip u label) =
      ModelCount24.flip u (ModelCount24.flip v label) := by
    by_cases same : u = v
    · subst v
      rfl
    funext i
    by_cases iu : i = u
    · subst i
      simp [ModelCount24.flip, same]
    by_cases iv : i = v
    · subst i
      simp [ModelCount24.flip, iu]
    · simp [ModelCount24.flip, iu, iv]
  unfold graphAction
  rw [flips, prod_sign_flip, prod_sign_flip]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [if_congr (graph.adj_comm v u) rfl rfl]
  ring

end QatlibQuantumCircuits.StabilizerZx14
