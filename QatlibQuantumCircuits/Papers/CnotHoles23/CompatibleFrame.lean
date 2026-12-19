module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Progress

/-!
# Reordering hole extractions without changing the endpoint labels

The surviving labels are those of the original circuit with the retired
holes already filled. This invariant makes the numbering at the end of
any successful trace the identity.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Frontier

open BinaryCircuit

variable {V H : Type*} [DecidableEq V] [DecidableEq H]

def Compatible (d : Frontier V H) (w : Word V H) : Prop :=
  Once w ∧ (∀ h ∈ d.holes, h ∈ names w) ∧ d.labels = frame d.holes 1 w

theorem advance_twice (e : Frame V H) (i : V) (h : H) :
    advance (advance e i h) i h = e := by
  ext a
  simp [advance]

theorem advance_eq (e : Frame V H) (i : V) (h : H) :
    advance e i h = e.trans (Equiv.swap (live e i) (saved e h)) := by
  ext x
  simp [advance,live,saved,Equiv.swap_apply_def,apply_ite e]

variable [Fintype V] [Fintype H] {w : Word V H} {d : Frontier V H}

theorem compatible_start (h : Once w) : (start w).Compatible w :=
  ⟨h,fun _ => List.mem_toFinset.mp,(all_open w 1 _ (fun _ => List.mem_toFinset.mpr)).1.symm⟩

omit [Fintype H] [Fintype V] in
theorem Compatible.finish (h : d.Compatible w) (hz : d.size = 0) : d.labels = 1 := by
  have h₀ : d.holes = ∅ := Finset.card_eq_zero.mp (Nat.add_eq_zero_iff.mp hz).2
  rw [h.2.2,h₀,(all_filled w 1).1]

theorem Compatible.next (h : d.Compatible w) (hd : d.Healthy) (i : V) (gs : List (Cnot V)) :
    (d.next i gs).Compatible w := by
  rw [Frontier.next,Frontier.pop,show (d.transform gs).point i = d.point i from rfl]
  cases e : d.point i with
  | inl _ => exact ⟨h.1,h.2⟩
  | inr k =>
    have hk := hd.live_hole e
    have hf := (view_splice h.1 d.holes hk (h.2.1 k hk)).2
    change frame (d.holes.erase k) 1 w = (frame d.holes 1 w).trans
      (Equiv.swap (saved (frame d.holes 1 w) k) (.inr k)) at hf
    change live d.labels i = Sum.inr k at e
    rw [← h.2.2,← e,Equiv.swap_comm,← advance_eq] at hf
    exact ⟨h.1,fun a ha => h.2.1 a (Finset.mem_of_mem_erase ha),hf.symm⟩

/-- The output segment in chronological order. -/
def rebuild (d : Frontier V H) (i : V) (gs : List (Cnot V)) (v : Word V H) : Word V H :=
  match d.point i with
  | .inl _ => v ++ block gs.reverse
  | .inr h => restoreStep v i h gs

omit [DecidableEq H] [DecidableEq V] [Fintype H] [Fintype V] in
theorem rebuild_gates (d : Frontier V H) (i : V) (gs : List (Cnot V)) (v : Word V H) :
    cnotList (d.rebuild i gs v) = cnotList v ++ gs.reverse := by
  rw [rebuild]
  split
  · rw [cnotList_append,cnotList_block]
  · rw [restoreStep,cnotList_append,cnotList_block,cnotList_append]
    simp [cnotList]

theorem rebuild_frame (i : V) (gs : List (Cnot V)) (v : Word V H)
    (he : CnotHoles23.finish 1 v = (d.next i gs).labels) :
    CnotHoles23.finish 1 (d.rebuild i gs v) = d.labels := by
  rw [Frontier.next,Frontier.pop,show (d.transform gs).point i = d.point i from rfl] at he
  rw [rebuild]
  cases e : d.point i with
  | inl _ =>
    rw [e] at he
    rw [finish_append,finish_block]
    exact he
  | inr h =>
    rw [e] at he
    change CnotHoles23.finish 1 v = advance d.labels i h at he
    change CnotHoles23.finish 1 (restoreStep v i h gs) = d.labels
    rw [restoreStep,finish_append,finish_block,finish_append,finish,finish,he,advance_twice]

theorem rebuild_parity (i : V) (gs : List (Cnot V)) (v : Word V H)
    (he : CnotHoles23.finish 1 v = (d.next i gs).labels)
    (hp : parity v = (d.next i gs).forward) :
    parity (d.rebuild i gs v) = d.forward := by
  rw [Frontier.next,Frontier.pop,show (d.transform gs).point i = d.point i from rfl] at he hp
  rw [rebuild]
  have hf : action d.labels gs.reverse * (action d.labels gs * d.forward) = d.forward := by
    rw [← Matrix.mul_assoc,(reverse_action _ _).1,one_mul]
  cases e : d.point i with
  | inl _ =>
    rw [e] at he hp
    rw [parity,temporal_append,circuitParity_append,temporal_block,address_word,he]
    exact (congrArg (action d.labels gs.reverse * ·) hp).trans hf
  | inr h =>
    rw [e] at he hp
    change CnotHoles23.finish 1 v = advance d.labels i h at he
    rw [step_parity,exposed,he,advance_twice,hp]
    exact hf

end QatlibQuantumCircuits.CnotHoles23.Frontier
