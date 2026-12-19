module

public import QatlibQuantumCircuits.Papers.Hopps25.Placement
public import QatlibQuantumCircuits.Papers.DepthOpt12.Rounds
public import QatlibQuantumCircuits.Papers.GraphCnot23.Elimination

/-!
# Existence on connected coupling maps

The rank criterion realizes a single nonzero parity on some wire.
Graph synthesis then realizes the entire resulting parity matrix with
adjacent gates. One can visit and undo each required row independently.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix GraphCnot23

variable {V H : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def rowCap (n : ℕ) := 2 * n * (n-1)

theorem expose {r : Bits V} (hr : r ≠ 0) :
    ∃ M : Mat V, IsUnit M ∧ ∃ i, M i = r := by
  have hf : DepthOpt12.Phase.Fits V [r] :=
    DepthOpt12.Phase.fits_succ (m := 0) rfl (by simpa using hr) le_rfl
  obtain ⟨w,t,h⟩ := (DepthOpt12.Phase.fits_iff (LinearMap.id : Bits V →ₗ[F] Bits V)
    Function.injective_id [r]).mp hf
  let j : Fin [r].length := ⟨0,by simp⟩
  refine ⟨circuitParity w,word_unit w,t j,?_⟩
  funext k
  have e : circuitParity w (t j) ⬝ᵥ Pi.single k 1 = r ⬝ᵥ Pi.single k 1 := h _ j
  simpa using e

theorem visit_nonzero {gs : List (Cnot V)} {r : Bits V} (h : Visits 1 gs r) : r ≠ 0 := by
  obtain ⟨l,_,i,_,rfl⟩ := h
  rw [mul_one]
  intro he
  have hrev : circuitParity l * circuitParity l.reverse = 1 := by
    simpa using circuitParity_rev_mul l.reverse
  have ht := congrArg (fun M : Mat V => M i i) hrev
  have hz : (circuitParity l * circuitParity l.reverse) i i = 0 := by simp [Matrix.mul_apply,he]
  exact zero_ne_one (α := F) (hz.symm.trans (ht.trans (one_apply_eq i)))

theorem excursion (hc : G.Preconnected) {r : Bits V} (hr : r ≠ 0) :
    ∃ gs : List (Cnot V), OnEdges G Finset.univ gs ∧ circuitParity gs = 1 ∧ Visits 1 gs r ∧
      gs.length ≤ 2 * rowCap (Fintype.card V) := by
  obtain ⟨M,hu,i,rfl⟩ := expose hr
  obtain ⟨_,gs,_,_,ha,he,hl⟩ := graph_synthesis hc M hu
  refine ⟨gs.reverse ++ gs,ha.append (by simpa using ha.reverse),?_,?_,?_⟩
  · rw [circuitParity_append]
    simpa using circuitParity_rev_mul gs.reverse
  · exact ⟨_,_,i,rfl,by rw [mul_one,he]⟩
  · rw [List.length_append,List.length_reverse,two_mul]
    exact Nat.add_le_add hl hl

theorem routed_bound (hc : G.Preconnected) {B : Mat V} (hu : IsUnit B)
    (rs : List (Record V H)) (hr : ∀ p ∈ rs, p.2 ≠ 0) :
    ∃ gs, (Job.mk G 1 B rs).Accepts gs ∧
      gs.length ≤ (2*rs.length+1) * rowCap (Fintype.card V) := by
  induction rs with
  | nil =>
    obtain ⟨_,gs,_,_,ha,he,hl⟩ := graph_synthesis hc B hu
    exact ⟨gs.reverse,⟨fun g hg => (ha g hg).2.2,by simpa using he,by simp⟩,
      by simpa [rowCap] using hl⟩
  | cons p rs ih =>
    obtain ⟨gs,hg,hl⟩ := ih (fun q hq => hr _ (List.mem_cons_of_mem _ hq))
    obtain ⟨ws,ha,he,hv,hw⟩ := excursion hc (hr p List.mem_cons_self)
    refine ⟨ws ++ gs,⟨?_,?_,?_⟩,?_⟩
    · intro g h
      exact (List.mem_append.mp h).elim (fun h => (ha _ h).2.2) (hg.1 g)
    · change circuitParity (ws ++ gs) * 1 = B
      rw [circuitParity_append,he,mul_one]
      exact hg.2.1
    · intro q hq
      rw [visits_append]
      rcases List.mem_cons.mp hq with rfl|hq
      · exact Or.inl hv
      · exact Or.inr (by rw [he,one_mul]; exact hg.2.2 _ hq)
    · rw [List.length_append,List.length_cons,
        show 2*(rs.length+1)+1 = 2 + (2*rs.length+1) by omega,add_mul]
      exact Nat.add_le_add hw hl

theorem reachable_iff (hc : G.Preconnected) (B : Mat V) (rs : List (Record V H)) :
    (∃ gs, (Job.mk G 1 B rs).Accepts gs) ↔ IsUnit B ∧ ∀ p ∈ rs, p.2 ≠ 0 := by
  constructor
  · rintro ⟨gs,_,he,hv⟩
    change circuitParity gs * 1 = B at he
    rw [mul_one] at he
    exact ⟨he ▸ word_unit gs,fun p hp => visit_nonzero (hv p hp)⟩
  · rintro ⟨hu,hr⟩
    obtain ⟨gs,hg,_⟩ := routed_bound hc hu rs hr
    exact ⟨gs,hg⟩

end QatlibQuantumCircuits.Hopps25
