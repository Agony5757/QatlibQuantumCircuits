module

public import QatlibQuantumCircuits.Papers.CnotHoles23.PartialComb

/-!
# Splicing at a named hole

When the old endpoint has no use in the suffix and the new input has no
use in the prefix, renaming the suffix by a transposition implements the
one-way identification in Algorithm 2. In particular no CNOT degenerates
into a self-loop. The remaining hole endpoints undergo the same renaming.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

variable {V H : Type*} [DecidableEq V] [DecidableEq H]

/-- One permissible scheduling split, including terminal holes. -/
def Splice (a b : V) (h : H) (u v : Word V H) : Prop :=
  a ≠ b ∧ ∃ l r, u = l ++ r ∧ Absent b l ∧ Absent a r ∧
    v = l ++ .hole a h :: r.map (onWires (Equiv.swap a b).toEmbedding)

theorem frame_relabel (s : Finset H) (e π : Frame V H) (w : Word V H) :
    frame s (e.trans π) w = (frame s e w).trans π := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => exact ih e
    | hole i h =>
      by_cases hh : h ∈ s
      · rw [frame,frame,ite_eq_left hh,ite_eq_left hh]
        exact ih (advance e i h)
      · rw [frame,frame,ite_eq_right hh,ite_eq_right hh]
        exact ih e

theorem render_relabel (s : Finset H) (e π : Frame V H) (w : Word V H) :
    render s (e.trans π) w = (render s e w).map (onWires π.toEmbedding) := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g =>
      rw [render,render,List.map_cons,ih];rfl
    | hole i h =>
      by_cases hh : h ∈ s
      · rw [render,render,ite_eq_left hh,ite_eq_left hh]
        exact ih (advance e i h)
      · rw [render,render,ite_eq_right hh,ite_eq_right hh,List.map_cons,ih];rfl

omit [DecidableEq V] [DecidableEq H] in
theorem map_unused (e : Equiv.Perm V) (g : Event V H) {i : V}
    (h : skips i g) : skips (e i) (onWires e.toEmbedding g) := by
  cases g <;> simp [skips,onWires] at h ⊢ <;> exact h

theorem undo_advance (e : Frame V H) (i : V) (h : H) :
    (advance e i h).trans (Equiv.swap (live e i) (saved e h)) = e := by
  ext x
  simp only [Equiv.trans_apply,advance,live,saved,Function.Embedding.coeFn_mk,
    Equiv.swap_apply_def,EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp_all

theorem saved_swapped (s : Finset H) (e : Frame V H) (w : Word V H)
    (i : V) {h : H} (hh : h ∉ names w) :
    saved (frame s (advance e i h) w) h = live e i ∧
    Absent (live e i) (render s (advance e i h) w) := by
  have hm := fresh_render s (advance e i h) w hh
  rw [saved_advance,ite_eq_left rfl] at hm
  exact ⟨hm.1,hm.2.1⟩

theorem fill_one (s : Finset H) (u v : Word V H) (i : V) (h : H)
    (hs : h ∈ s) (hu : h ∉ names u) (hv : h ∉ names v) :
    let w := u ++ .hole i h :: v
    let x := saved (frame s 1 w) h
    let y : V ⊕ H := .inr h
    Splice x y h (render s 1 w) (render (s.erase h) 1 w) ∧
    frame (s.erase h) 1 w = (frame s 1 w).trans (Equiv.swap x y) := by
  dsimp only
  obtain ⟨he,ha,he',ha'⟩ := fresh_render s 1 u hu
  let e := frame s 1 u
  change saved e h = Sum.inr h at he
  have hf := saved_swapped s e v i hv
  obtain ⟨_,_,hf',hr'⟩ := fresh_render s e v hv
  have hp : (advance e i h).trans (Equiv.swap (live e i) (.inr h)) = e := by
    simpa only [he] using undo_advance e i h
  simp only [frame_append,render_append,frame,render,hs,↓reduceIte,Finset.notMem_erase,he',ha']
  change Splice (saved (frame s (advance e i h) v) h) _ h
    (_ ++ render s (advance e i h) v) (_ ++ .hole (live e i) h :: render (s.erase h) e v) ∧
    frame (s.erase h) e v = _
  rw [hf.1,hf',hr']
  have hd : live e i ≠ Sum.inr h := by rw [← he]; simp [live,saved]
  refine ⟨⟨hd,render s 1 u,render s (advance e i h) v,rfl,ha,hf.2,?_⟩,?_⟩
  · rw [← render_relabel,hp]
  · rw [← frame_relabel,hp]

end QatlibQuantumCircuits.CnotHoles23
