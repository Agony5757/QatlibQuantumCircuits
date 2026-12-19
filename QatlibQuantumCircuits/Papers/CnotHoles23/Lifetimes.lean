module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Temporal

/-!
# Fresh temporal labels and the chains of Algorithm 3

A cut has a single predecessor in the logical wire's history. Histories
have no repeated vertices and different histories are disjoint. Their last
vertices give the active row labels. A slot need not be populated when the
ambient type of possible names is larger than the actual list of cuts.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

variable {V H : Type*} [DecidableEq V]

def history (w : Word V H) (i : V) : List H :=
  (cuts w).filterMap fun p => if p.1 = i then some p.2 else none

def chain (w : Word V H) (i : V) : List (V ⊕ H) :=
  .inl i :: (history w i).map Sum.inr

theorem mem_history (w : Word V H) (i : V) (h : H) :
    h ∈ history w i ↔ (i,h) ∈ cuts w := by
  simp [history,List.mem_filterMap]

theorem history_sub (w : Word V H) (i : V) : (history w i).Sublist (names w) := by
  induction w with
  | nil => exact .slnil
  | cons a w ih =>
    cases a with
    | cx g => exact ih
    | hole j h =>
      by_cases hj : j=i
      · subst j
        simpa [history,names,cuts] using ih.cons_cons h
      · simpa [history,names,cuts,hj] using ih.cons h

theorem simple_chain {w : Word V H} (h : Once w) (i : V) : (chain w i).Nodup := by
  rw [chain,List.nodup_cons]
  exact ⟨by simp,(h.sublist (history_sub w i)).map Sum.inr_injective⟩

theorem distinct_chain {w : Word V H} (h : Once w) {i j : V} (ne : i ≠ j) :
    (chain w i).Disjoint (chain w j) := by
  intro x hx ht
  cases x with
  | inl k => simp [chain] at hx ht; exact ne (hx.symm.trans ht)
  | inr k =>
    simp [chain,mem_history] at hx ht
    have e : (i,k) = (j,k) := List.inj_on_of_nodup_map h hx ht rfl
    exact ne (congrArg Prod.fst e)

theorem chain_cover {w : Word V H} (h : ∀ a, a ∈ names w) (x : V ⊕ H) :
    ∃ i, x ∈ chain w i := by
  cases x with
  | inl i => exact ⟨i,List.mem_cons_self⟩
  | inr a =>
    obtain ⟨⟨i,b⟩,hb,e⟩ := List.mem_map.mp (h a)
    change b=a at e
    subst b
    exact ⟨i,by simp [chain,mem_history,hb]⟩

variable [DecidableEq H]

/-- The physical row for a live logical wire is its latest temporal label. -/
theorem endpoint {w : Word V H} (hw : Once w) (i : V) :
    (chain w i).getLast? = some (live (finish 1 w) i) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have hn := List.nodup_append.mp (show (names w ++ names [a]).Nodup by
      rw [← names_append]; exact hw)
    have he := ih hn.1
    rw [finish_append]
    cases a with
    | cx g => simpa [chain,history,cuts_append,finish,show cuts ([Event.cx g] : Word V H) = [] from rfl] using he
    | hole j h =>
      have hh : h ∉ names w := fun m => hn.2.2 h m h (by simp [names,cuts]) rfl
      have hf : saved (finish 1 w) h = Sum.inr h := fresh_port _ _ hh
      have hs : history (w ++ [.hole j h]) i =
          history w i ++ (if j=i then [h] else []) := by
        by_cases hj : j=i <;> simp [history,cuts,hj]
      rw [finish,finish,live_advance,hf]
      by_cases hj : j=i
      · subst j
        rw [chain,hs,ite_eq_left rfl,List.map_append,← List.cons_append]
        rw [List.getLast?_append]
        simp
      · simpa [chain,hs,hj,Ne.symm hj] using he

/-- At each cut the row saved in its named port is exactly the previous
endpoint. It remains there for the rest of the circuit. -/
theorem predecessor (u v : Word V H) (i : V) (h : H)
    (hw : Once (u ++ .hole i h :: v)) :
    saved (finish 1 (u ++ .hole i h :: v)) h = live (finish 1 u) i := by
  have ht : Once (.hole i h :: v) := (List.nodup_append.mp
    (show (names u ++ names (.hole i h :: v)).Nodup by rw [← names_append]; exact hw)).2.1
  have hm : h ∉ names v := (List.nodup_cons.mp
    (show (h::names v).Nodup from ht)).1
  rw [finish_append,finish,fresh_port _ _ hm,saved_advance,ite_eq_left rfl]

omit [DecidableEq V] [DecidableEq H] in
theorem available (e : Frame V H) (x : V ⊕ H) :
    (∀ h, x ≠ saved e h) ↔ ∃ i, live e i = x := by
  constructor
  · intro hx
    obtain ⟨i,rfl⟩ := e.surjective x
    cases i with
    | inl i => exact ⟨i,rfl⟩
    | inr h => exact (hx h rfl).elim
  · rintro ⟨i,rfl⟩ h
    simp [live,saved]

end QatlibQuantumCircuits.CnotHoles23
