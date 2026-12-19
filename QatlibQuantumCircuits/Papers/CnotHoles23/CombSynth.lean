module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Reduction

/-!
# Constructing an elimination with a connected finish

Carry the uneliminated logical matrix backwards over the original circuit.
A CNOT changes that matrix for free. At the latest cut one adjacent RowCol
pivot isolates its output. All other residual row operations pass to the
preceding interval, so no interval need be synthesized separately. Original
wires are removed only at the end using a connected elimination order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open Matrix BinaryCircuit GraphCnot23 SimpleGraph

variable {V H : Type*} [DecidableEq V] [Fintype V] [DecidableEq H] [Fintype H]
variable {G : SimpleGraph V}

omit [DecidableEq V] in
theorem all_linked (hc : G.Preconnected) : Linked G Finset.univ := by
  rw [Linked,Finset.coe_univ]
  exact (induceUnivIso G).preconnected_iff.mpr hc

/-- One backward step at the latest named cut on any logical wire. -/
theorem extract_latest (hc : G.Preconnected) (u : Word V H) (i : V) {h : H}
    (hh : h ∉ names u) {M : Mat V} (hm : IsUnit M) :
    ∃ gs : List (Cnot V), OnEdges G Finset.univ gs ∧
      gs.length ≤ 4 * (Fintype.card V - 1) ∧ IsUnit (circuitParity gs * M) ∧
      extendRows (exposed u i h) (circuitParity gs) * pending (u++[.hole i h]) M =
        pending u (circuitParity gs * M) ∧
      Fixed (pending u (circuitParity gs * M)) (.inr h) := by
  obtain ⟨gs,hg,hl,hf⟩ := isolate_pivot (all_linked hc) (Finset.mem_univ i) hm
    (by simp [Isolated])
  have hi : Fixed (circuitParity gs * M) i := hf i (by simp)
  exact ⟨gs,hg,by simpa using hl,(word_unit gs).mul hm,pending_cut _ _ _ _ _ hi,
    pending_fresh _ _ hh⟩

/-- At most four times the number of other logical wires per cut, plus
one ordinary graph synthesis at the original width. -/
def budget (n m : ℕ) := 2*n*(n-1) + m*(4*(n-1))

theorem build_trace (hc : G.Preconnected) (w : Word V H) (hw : Once w)
    (M : Mat V) (hm : IsUnit M) :
    ∃ v : Word V H, Reduction G (pending w M) v ∧ cuts v = cuts w ∧
      (cnotList v).length ≤ budget (Fintype.card V) (cuts w).length := by
  induction w using List.reverseRecOn generalizing M with
  | nil =>
    obtain ⟨l,gs,ho,ht,_,_,hl⟩ := graph_synthesis hc M hm
    have he : pending ([] : Word V H) M = extendRows 1 M := by
      simp [pending,finish,parity,temporal,circuitParity]
    rw [he]
    exact ⟨block gs.reverse,.base ho ht,cuts_block _,by simpa [cuts,budget] using hl⟩
  | append_singleton w a ih =>
    have hn := List.nodup_append.mp (show (names w ++ names [a]).Nodup by
      rw [← names_append];exact hw)
    cases a with
    | cx g =>
      have hg : IsUnit g.parity := by simpa [circuitParity] using word_unit [g]
      obtain ⟨v,t,hv,hl⟩ := ih hn.1 _ (hm.mul hg)
      rw [pending_cx,cuts_append,show cuts ([Event.cx g] : Word V H) = [] from rfl,
        List.append_nil]
      exact ⟨v,t,hv,hl⟩
    | hole i h =>
      have hh : h ∉ names w := fun m => hn.2.2 h m h (by simp [names,cuts]) rfl
      obtain ⟨gs,hg,hb,hu,he,hf⟩ := extract_latest hc w i hh hm
      obtain ⟨v,t,hv,hl⟩ := ih hn.1 _ hu
      have hx : exposed v i h = exposed w i h := by rw [exposed,exposed,same_frame 1 hv]
      rw [← hx] at he
      have hn' : h ∉ names v := by rw [names,hv];exact hh
      refine ⟨restoreStep v i h gs,.retire hn' hg (he.symm ▸ hf) (he.symm ▸ t),?_,?_⟩
      · rw [cuts_step,hv,cuts_append]; rfl
      · rw [restoreStep,cnotList_append,cnotList_append,cnotList_block,
          show cnotList ([Event.hole i h] : Word V H) = [] from rfl,List.append_nil,
          List.length_append,List.length_reverse,cuts_append,List.length_append]
        change _ ≤ budget _ ((cuts w).length + 1)
        rw [budget,Nat.add_mul,one_mul,← Nat.add_assoc]
        exact Nat.add_le_add hl hb

/-- There is a legal complete trace for every cut circuit. The output has
the same labelled cuts, and the bound is independent of the input CNOT count. -/
theorem comb_synth (hc : G.Preconnected) (w : Word V H) (hw : Once w) :
    ∃ v : Word V H, Reduction G (parity w) v ∧ cuts v = cuts w ∧
      (cnotList v).length ≤ budget (Fintype.card V) (cuts w).length := by
  simpa only [pending,extend_one,one_mul] using build_trace hc w hw 1 isUnit_one

end QatlibQuantumCircuits.CnotHoles23
