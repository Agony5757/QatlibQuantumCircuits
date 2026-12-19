module

public import QatlibQuantumCircuits.Papers.GraphCnot23.KeyQubits
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.List.Chain

/-!
# Connected suffixes of a key-qubit order

Chen et al., arXiv:2310.00592v2, §III.A–B. Recompute the non-cut vertices
after each deletion. Record each choice exactly once, including the first
one, and finish in path order as soon as the remainder has a Hamiltonian path.
The final empty suffix is preconnected by vacuity.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}

/-- The active part of the undirected hardware graph has at most one component. -/
def Linked (G : SimpleGraph V) (s : Finset V) : Prop :=
  (G.induce (s : Set V)).Preconnected

/-- A key vertex distinct from a prescribed root has an active neighbour and
can be removed without disconnecting the remaining vertices. -/
theorem peel_key (h : Linked G s) (root : V) (hs : 1 < s.card) :
    ∃ v ∈ s, v ≠ root ∧ Linked G (s.erase v) ∧
      ∃ p ∈ s.erase v, G.Adj v p := by
  have : Nontrivial ↥s := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hs)
  let H := G.induce (s : Set V)
  have hh : H.Connected := ⟨h⟩
  obtain ⟨u, w, ne, hu, hw⟩ := two_key_qubits hh
  obtain ⟨v, vn, hv⟩ : ∃ v : ↥s, v.val ≠ root ∧
      (H.induce ({v}ᶜ : Set ↥s)).Connected := by
    by_cases e : u.val = root
    · exact ⟨w, fun eq => ne (Subtype.ext (e.trans eq.symm)), hw⟩
    · exact ⟨u, e, hu⟩
  obtain ⟨p, e⟩ := hh.preconnected.exists_adj_of_nontrivial v
  refine ⟨v, v.property, vn, ?_, p, Finset.mem_erase.mpr
    ⟨fun eq => e.ne (Subtype.ext eq.symm), p.property⟩, e⟩
  let f : H.induce ({v}ᶜ : Set ↥s) →g G.induce (↑(s.erase v.val) : Set V) :=
    ⟨fun a => ⟨a.val.val, Finset.mem_erase.mpr
      ⟨fun eq => a.property (Subtype.ext eq), a.val.property⟩⟩, fun he => he⟩
  apply hv.preconnected.map f
  intro b
  obtain ⟨bn, bs⟩ := Finset.mem_erase.mp b.property
  exact ⟨⟨⟨b.val, bs⟩, fun eq => bn (congrArg Subtype.val eq)⟩, rfl⟩

/-- A Hamiltonian finish is a chain listing the active vertices without repetition. -/
def PathOrder (G : SimpleGraph V) (s : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.toFinset = s ∧ l.IsChain G.Adj

/-- Every suffix of a path is still connected in the induced coupling graph. -/
theorem path_suffix {l : List V} (h : l.IsChain G.Adj) (k : ℕ) :
    Linked G (l.drop k).toFinset := by
  suffices ∀ t : List V, t.IsChain G.Adj → Linked G t.toFinset from
    this _ (h.drop k)
  intro t
  induction t with
  | nil =>
    intro _
    rw [Linked, show (([].toFinset : Finset V) : Set V) = ∅ by ext; simp]
    exact Preconnected.of_subsingleton
  | cons a t ih =>
    intro ht
    cases t with
    | nil =>
      rw [Linked, show ([a].toFinset : Set V) = {a} by ext; simp]
      exact Preconnected.of_subsingleton
    | cons b u =>
      obtain ⟨hab, hbu⟩ := List.isChain_cons_cons.mp ht
      have hc := connected_induce_union
        (s := {a}) (t := ((b :: u).toFinset : Set V))
        Preconnected.of_subsingleton (ih hbu) (Set.mem_singleton a)
        (show b ∈ ((b :: u).toFinset : Set V) by simp) hab
      rw [Linked, show ((a :: b :: u).toFinset : Set V) =
        {a} ∪ ((b :: u).toFinset : Set V) by ext; simp [or_left_comm]]
      exact hc.preconnected

/-- The two branches of the key-qubit policy. In the recursive branch the
chosen vertex is both recorded and deleted before considering the next key. -/
inductive KeyOrder (G : SimpleGraph V) : Finset V → List V → Prop
  | finish {s : Finset V} {l : List V} (path : PathOrder G s l) : KeyOrder G s l
  | step {s : Finset V} {v : V} {l : List V} (noPath : ¬ ∃ p, PathOrder G s p)
      (active : v ∈ s) (key : Linked G (s.erase v))
      (rest : KeyOrder G (s.erase v) l) : KeyOrder G s (v :: l)

/-- A key can always be chosen until a Hamiltonian suffix exists. The
well-founded measure is the number of unassigned physical vertices. -/
theorem key_order_exists (h : Linked G s) : ∃ l, KeyOrder G s l := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases path : ∃ p, PathOrder G s p
    · obtain ⟨p, hp⟩ := path
      exact ⟨p, .finish hp⟩
    have hn : s.Nonempty := by
      by_contra hempty
      exact path ⟨[], by simp [PathOrder, Finset.not_nonempty_iff_eq_empty.mp hempty]⟩
    obtain ⟨r, hr⟩ := hn
    have hs : 1 < s.card := by
      by_contra! hc
      have he := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr ⟨r, hr⟩))
      obtain ⟨a, rfl⟩ := he
      exact path ⟨[a], by simp [PathOrder]⟩
    obtain ⟨v, hv, _, hk, _⟩ := peel_key h r hs
    obtain ⟨l, hl⟩ := ih (s.erase v) (Finset.erase_ssubset hv) hk
    exact ⟨v :: l, .step path hv hk hl⟩

/-- All choices allowed by the policy give a bijective order. Every remaining
induced graph, including every Hamiltonian suffix, stays preconnected. -/
theorem KeyOrder.correct {l : List V} (order : KeyOrder G s l) (h : Linked G s) :
    l.Nodup ∧ l.toFinset = s ∧ ∀ k : ℕ, Linked G (l.drop k).toFinset := by
  induction order with
  | finish path => exact ⟨path.1, path.2.1, path_suffix path.2.2⟩
  | @step s v l _ active key _ ih =>
    obtain ⟨hn, he, hs⟩ := ih key
    have hvs : v ∉ l := fun hv => by
      have hm := List.mem_toFinset.mpr hv
      rw [he] at hm
      exact Finset.notMem_erase _ _ hm
    have hall : (v :: l).toFinset = s := by
      rw [List.toFinset_cons, he, Finset.insert_erase active]
    refine ⟨List.nodup_cons.mpr ⟨hvs, hn⟩, hall, ?_⟩
    rintro (_ | k)
    · simpa only [List.drop_zero, hall] using h
    · exact hs k

end QatlibQuantumCircuits.GraphCnot23
