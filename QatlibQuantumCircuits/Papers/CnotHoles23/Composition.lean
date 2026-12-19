module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Splice

/-!
# Algorithm 2 for combs obtained from cutting

A state consists of the current circuit and a labelled relation of unfilled
holes. A successful step records the ordering split, the new gates, the
one-way renaming on the relation and the no-self-loop check. Every order
of the distinct cut names admits such a derivation.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

variable {V H Q : Type*}

structure Comb (Q H : Type*) where
  gates : Word Q H
  pending : Finset H
  source : H → Q
  dest : H → Q

variable [DecidableEq Q] [DecidableEq H]

def identify (a b x : Q) : Q := if x=b then a else x

def Fill (c : Comb Q H) (h : H) (d : Comb Q H) : Prop :=
  h ∈ c.pending ∧ Splice (c.source h) (c.dest h) h c.gates d.gates ∧
  d.pending = c.pending.erase h ∧
  ∀ k ∈ d.pending, d.source k = identify (c.source h) (c.dest h) (c.source k) ∧
    d.dest k = identify (c.source h) (c.dest h) (c.dest k) ∧ d.source k ≠ d.dest k

inductive Process : Comb Q H → List H → Comb Q H → Prop
  | nil (c) : Process c [] c
  | cons {c d t h l} (f : Fill c h d) (r : Process d l t) : Process c (h::l) t

omit [DecidableEq H] in
theorem split_name {w : Word V H} {h : H} (hw : Once w) (hh : h ∈ names w) :
    ∃ (u v : Word V H) (i : V), w = u ++ .hole i h :: v ∧ h ∉ names u ∧ h ∉ names v := by
  induction w with
  | nil => simp [names,cuts] at hh
  | cons a w ih =>
    cases a with
    | cx g =>
      obtain ⟨u,v,i,rfl,hu,hv⟩ := ih hw hh
      exact ⟨.cx g::u,v,i,rfl,hu,hv⟩
    | hole j k =>
      have he : k ∉ names w ∧ Once w := List.nodup_cons.mp hw
      rcases List.mem_cons.mp hh with rfl|hm
      · exact ⟨[],w,j,rfl,by simp [names,cuts],he.1⟩
      · have hn : h ≠ k := by rintro rfl; exact he.1 hm
        obtain ⟨u,v,i,rfl,hu,hv⟩ := ih he.2 hm
        exact ⟨.hole j k::u,v,i,rfl,fun h' => (List.mem_cons.mp h').elim hn hu,hv⟩

variable [DecidableEq V]

def view (w : Word V H) (s : Finset H) : Comb (V ⊕ H) H :=
  ⟨render s 1 w,s,saved (frame s 1 w),Sum.inr⟩

theorem view_splice {w : Word V H} (hw : Once w) (s : Finset H) {h : H}
    (hs : h ∈ s) (hh : h ∈ names w) :
    Splice ((view w s).source h) (.inr h) h (view w s).gates (view w (s.erase h)).gates ∧
    frame (s.erase h) 1 w =
      (frame s 1 w).trans (Equiv.swap ((view w s).source h) (.inr h)) := by
  obtain ⟨u,v,i,rfl,hu,hv⟩ := split_name hw hh
  exact fill_one s u v i h hs hu hv

theorem view_fill {w : Word V H} (hw : Once w) (s : Finset H)
    (hs : ∀ h ∈ s, h ∈ names w) {h : H} (hh : h ∈ s) :
    Fill (view w s) h (view w (s.erase h)) := by
  obtain ⟨he,hf⟩ := view_splice hw s hh (hs _ hh)
  refine ⟨hh,he,rfl,?_⟩
  intro k hk
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
  refine ⟨?_,?_,(view_splice hw (s.erase h) hk (hs _ hm)).1.1⟩
  · have hne' : saved (frame s 1 w) k ≠ (view w s).source h := by
      simp [view,saved,hne]
    change saved (frame (s.erase h) 1 w) k =
      identify ((view w s).source h) (.inr h) (saved (frame s 1 w) k)
    unfold saved at hne'
    rw [hf,saved,Equiv.trans_apply,Equiv.swap_apply_def,ite_eq_right hne']
    rfl
  · simp [identify,view,hne]

theorem process_order {w : Word V H} (hw : Once w) (l : List H) (hl : l.Nodup)
    (hs : ∀ h ∈ l, h ∈ names w) :
    Process (view w l.toFinset) l (view w ∅) := by
  induction l with
  | nil => exact .nil _
  | cons h l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    have f := view_fill hw (h::l).toFinset (fun a ha => hs a (List.mem_toFinset.mp ha))
      (List.mem_toFinset.mpr List.mem_cons_self)
    have e : (h::l).toFinset.erase h = l.toFinset := by simp [hn]
    rw [e] at f
    exact .cons f (ih ht (fun a ha => hs a (List.mem_cons_of_mem h ha)))

def opened (w : Word V H) : Comb (V ⊕ H) H :=
  ⟨(temporal 1 w).map Event.cx,(names w).toFinset,saved (finish 1 w),Sum.inr⟩

theorem compose_all {w : Word V H} (hw : Once w) (l : List H) (hl : l.Perm (names w)) :
    Process (opened w) l (view w ∅) ∧
    (view w ∅).gates = w.map (onWires (live 1)) ∧ (view w ∅).pending = ∅ := by
  have h := process_order hw l (hl.nodup_iff.mpr hw) (fun _ => hl.mem_iff.mp)
  have he : l.toFinset = (names w).toFinset := by ext; simp [hl.mem_iff]
  rw [he] at h
  obtain ⟨hf,hr⟩ := all_open w 1 (names w).toFinset (fun _ => List.mem_toFinset.mpr)
  have eq : view w (names w).toFinset = opened w := by rw [view,opened,hf,hr]
  rw [eq] at h
  exact ⟨h,(all_filled w 1).2,rfl⟩

end QatlibQuantumCircuits.CnotHoles23
