module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Composition

/-!
# Placement immediately before the first use

Between the chosen cut and the first gate on the successor, neither
endpoint is touched. The plug moves through exactly those gates. If the
successor has no use, the insertion can be made at the output.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open Matrix

variable {V H : Type*}

def Immediate (i : V) : Word V H → Prop
  | [] => True
  | a :: _ => ¬skips i a

theorem first_use (i : V) (w : Word V H) :
    ∃ l r, w = l++r ∧ Absent i l ∧ Immediate i r := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp [Absent],trivial⟩
  | cons a w ih =>
    by_cases h : skips i a
    · obtain ⟨l,r,rfl,hl,hr⟩ := ih
      refine ⟨a::l,r,rfl,?_,hr⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hm
      · exact h
      · exact hl g hm
    · exact ⟨[],a::w,rfl,by simp [Absent],h⟩

variable [DecidableEq V]

theorem skip_commute (p : H → Local) (ψ : Amplitudes V) (M : Local) {i : V} {g : Event V H}
    (h : skips i g) : step p (localAction i M ψ) g = localAction i M (step p ψ g) := by
  funext x
  cases g with
  | cx a =>
    obtain ⟨hc,ht⟩ := h
    simp only [step,Function.comp_apply,localAction,toggle,Function.update_of_ne hc,
      Function.update_of_ne ht,Function.update_of_ne ht.symm,Function.update_comm ht]
  | hole j k =>
    change j ≠ i at h
    simp only [step,localAction,Function.update_of_ne h,Function.update_of_ne h.symm,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [Function.update_comm h,mul_left_comm]

theorem pass_idle (p : H → Local) (ψ : Amplitudes V) (M : Local) {i : V} {w : Word V H}
    (h : Absent i w) : play p w (localAction i M ψ) = localAction i M (play p w ψ) := by
  induction w generalizing ψ with
  | nil => rfl
  | cons a w ih =>
    change play p w (step p (localAction i M ψ) a) = localAction i M (play p w (step p ψ a))
    rw [skip_commute _ _ _ (h _ List.mem_cons_self)]
    exact ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem idle_map {a b : V} {u : Word V H} (ha : Absent a u) (hb : Absent b u) :
    u.map (onWires (Equiv.swap a b).toEmbedding) = u := by
  apply List.map_congr_left (g:=id) _ |>.trans (List.map_id _)
  intro g h
  have ea := ha g h
  have eb := hb g h
  cases g with
  | cx t =>
    obtain ⟨ha₁,ha₂⟩ := ea
    obtain ⟨hb₁,hb₂⟩ := eb
    simp [onWires,Equiv.swap_apply_of_ne_of_ne ha₁ hb₁,Equiv.swap_apply_of_ne_of_ne ha₂ hb₂]
  | hole i k =>
    change i ≠ a at ea
    change i ≠ b at eb
    simp [onWires,Equiv.swap_apply_of_ne_of_ne ea eb]

omit [DecidableEq V] in
theorem absent_append {i : V} {l r : Word V H} :
    Absent i (l++r) ↔ Absent i l ∧ Absent i r := by simp [Absent,List.mem_append,or_imp,forall_and]

/-- Every splice can be executed at the first successor gate, followed by
commuting the inserted gate back through disjoint operations. -/
theorem Splice.at_first {a b : V} {h : H} {u v : Word V H} (s : Splice a b h u v) :
    ∃ l r, u = l++r ∧ Absent b l ∧ Absent a r ∧ Immediate b r ∧
      ∀ p : H → Local, play p v =
        play p (l ++ .hole a h :: r.map (onWires (Equiv.swap a b).toEmbedding)) := by
  obtain ⟨_,l,r,rfl,hl,hr,rfl⟩ := s
  obtain ⟨m,t,rfl,hm,ht⟩ := first_use b r
  obtain ⟨ha,hb⟩ := absent_append.mp hr
  refine ⟨l++m,t,(List.append_assoc ..).symm,absent_append.mpr ⟨hl,hm⟩,hb,ht,?_⟩
  intro p
  funext ψ
  rw [List.map_append,idle_map ha hm,play_append,play_append,play_append]
  change play p (_ ++ _) (localAction a (p h) (play p l ψ)) =
    play p _ (localAction a (p h) (play p m (play p l ψ)))
  rw [play_append,pass_idle _ _ _ ha]

end QatlibQuantumCircuits.CnotHoles23
