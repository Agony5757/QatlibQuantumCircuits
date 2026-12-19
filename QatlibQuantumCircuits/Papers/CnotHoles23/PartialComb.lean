module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Cut

/-!
# Partially filled temporal circuits

An open name splits a lifetime. A filled name is an ordinary single-wire
operation. This interpolation keeps the original chronological witness
while allowing the names to be filled in any order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit

variable {V H Q : Type*}

def onWires (e : V ↪ Q) : Event V H → Event Q H
  | .cx g => .cx ⟨e g.control,e g.target,e.injective.ne g.distinct⟩
  | .hole i h => .hole (e i) h

def skips (i : V) : Event V H → Prop
  | .cx g => g.control ≠ i ∧ g.target ≠ i
  | .hole j _ => j ≠ i

def Absent (i : V) (w : Word V H) := ∀ g ∈ w, skips i g

variable [DecidableEq V] [DecidableEq H]

def frame (s : Finset H) (e : Frame V H) : Word V H → Frame V H
  | [] => e
  | .cx _ :: w => frame s e w
  | .hole i h :: w => frame s (if h ∈ s then advance e i h else e) w

def render (s : Finset H) (e : Frame V H) : Word V H → Word (V ⊕ H) H
  | [] => []
  | .cx g :: w => .cx (address e g) :: render s e w
  | .hole i h :: w =>
      if h ∈ s then render s (advance e i h) w else .hole (live e i) h :: render s e w

theorem frame_append (s : Finset H) (e : Frame V H) (u v : Word V H) :
    frame s e (u++v) = frame s (frame s e u) v := by
  induction u generalizing e with
  | nil => rfl
  | cons a u ih => cases a <;> simp [frame,ih]

theorem render_append (s : Finset H) (e : Frame V H) (u v : Word V H) :
    render s e (u++v) = render s e u ++ render s (frame s e u) v := by
  induction u generalizing e with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | cx g => simp [frame,render,ih]
    | hole i h => by_cases hh : h ∈ s <;> simp [frame,render,ih,hh]

theorem all_open (w : Word V H) (e : Frame V H) (s : Finset H)
    (hs : ∀ h ∈ names w, h ∈ s) :
    frame s e w = finish e w ∧ render s e w = (temporal e w).map Event.cx := by
  induction w generalizing e with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    cases a with
    | cx g =>
      obtain ⟨hf,hr⟩ := ih e hs
      simp [frame,render,temporal,finish,hf,hr]
    | hole i h =>
      have hm : h ∈ s := hs h (by simp [names,cuts])
      simpa [frame,render,temporal,finish,hm] using
        ih (advance e i h) (fun a ha => hs a (List.mem_cons_of_mem _ ha))

theorem all_filled (w : Word V H) (e : Frame V H) :
    frame ∅ e w = e ∧ render ∅ e w = w.map (onWires (live e)) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    cases a <;> simp [frame,render,ih.1,ih.2,onWires,address]

theorem fresh_render (s : Finset H) (e : Frame V H) (w : Word V H)
    {h : H} (hh : h ∉ names w) :
    saved (frame s e w) h = saved e h ∧ Absent (saved e h) (render s e w) ∧
    frame (s.erase h) e w = frame s e w ∧ render (s.erase h) e w = render s e w := by
  induction w generalizing e with
  | nil => simp [frame,render,Absent]
  | cons a w ih =>
    cases a with
    | cx g =>
      obtain ⟨hf,ha,hf',hr⟩ := ih e hh
      simp only [frame,render,hf,hf',hr,true_and,and_true]
      intro a m
      rcases List.mem_cons.mp m with rfl|m
      · simp [skips,address,saved,live]
      · exact ha _ m
    | hole i k =>
      have he : h ≠ k ∧ h ∉ names w := by simpa [names,cuts] using hh
      by_cases hk : k ∈ s
      · have eq : saved (advance e i k) h = saved e h := by rw [saved_advance,ite_eq_right he.1]
        have km : k ∈ s.erase h := Finset.mem_erase.mpr ⟨he.1.symm,hk⟩
        simpa only [frame,render,km,hk,↓reduceIte,eq] using
          ih (advance e i k) he.2
      · obtain ⟨hf,ha,hf',hr⟩ := ih e he.2
        simp only [frame,render,Finset.mem_erase,hk,and_false,↓reduceIte,hf,hf',hr,true_and,and_true]
        intro a m
        rcases List.mem_cons.mp m with rfl|m
        · simp [skips,live,saved]
        · exact ha _ m

end QatlibQuantumCircuits.CnotHoles23
