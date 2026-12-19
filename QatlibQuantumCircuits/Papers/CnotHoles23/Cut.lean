module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Lifetimes
public import QatlibQuantumCircuits.Papers.CnotHoles23.Physical
public import Mathlib.Data.List.FinRange

/-!
# Cutting and reinserting arbitrary single-qubit gates

A distinct index is allocated to each occurrence, including two consecutive
identical gates and the terminal gate. The extracted map is list lookup.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

variable {V H K J : Type*}

def renameEvent (f : H → K) : Event V H → Event V K
  | .cx g => .cx g
  | .hole i h => .hole i (f h)

def rename (f : H → K) (w : Word V H) : Word V K := w.map (renameEvent f)

theorem names_rename (f : H → K) (w : Word V H) :
    names (rename f w) = (names w).map f := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [names,cuts,rename,renameEvent] at ih ⊢ <;> exact ih

theorem gates_rename (f : H → K) (w : Word V H) :
    cnotList (rename f w) = cnotList w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [cnotList,rename,renameEvent] at ih ⊢ <;> exact ih

theorem rename_comp (g : K → J) (f : H → K) (w : Word V H) :
    rename g (rename f w) = rename (g ∘ f) w := by
  unfold rename
  rw [List.map_map]
  congr 1
  funext a
  cases a <;> rfl

/-- Each incoming hole receives the next unused label. -/
def cut : (w : Word V H) → Word V (Fin (names w).length)
  | [] => []
  | .cx g :: w => .cx g :: cut w
  | .hole i _ :: w => .hole i (0 : Fin ((names w).length+1)) :: rename Fin.succ (cut w)

theorem cut_names (w : Word V H) : names (cut w) = List.finRange (names w).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => exact ih
    | hole i h =>
      change (0 : Fin ((names w).length+1)) :: names (rename Fin.succ (cut w)) =
        List.finRange ((names w).length+1)
      rw [names_rename,ih,List.finRange_succ]

theorem cut_once (w : Word V H) : Once (cut w) := by
  rw [Once,cut_names];exact List.nodup_finRange _

theorem all_cut (w : Word V H) (h : Fin (names w).length) : h ∈ names (cut w) := by
  rw [cut_names];exact List.mem_finRange _

theorem cut_gates (w : Word V H) : cnotList (cut w) = cnotList w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => exact congrArg (List.cons g) ih
    | hole i h => exact (gates_rename _ _).trans ih

/-- Reconnect by the original occurrence map. This is syntactic equality. -/
theorem reconnect (w : Word V H) : rename (names w).get (cut w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => exact congrArg (List.cons (.cx g)) ih
    | hole i h =>
      change Event.hole i h :: rename (h::names w).get (rename Fin.succ (cut w)) =
        .hole i h :: w
      rw [rename_comp]
      exact congrArg (List.cons (.hole i h)) ih

variable [DecidableEq V]

theorem cut_size [Fintype V] (w : Word V H) :
    Fintype.card (V ⊕ Fin (names w).length) = Fintype.card V + (cuts w).length ∧
    (temporal 1 (cut w)).length = (cnotList w).length := by
  rw [temporal_count,cut_gates]
  simp [names]

theorem play_rename (f : H → K) (p : K → Local) (w : Word V H) :
    play p (rename f w) = play (p ∘ f) w := by
  funext ψ
  induction w generalizing ψ with
  | nil => rfl
  | cons a w ih =>
    change play p (rename f w) (step p ψ (renameEvent f a)) = play (p ∘ f) w _
    rw [ih]
    cases a <;> rfl

theorem cut_recovers (p : H → Local) (w : Word V H) :
    play (p ∘ (names w).get) (cut w) = play p w := by rw [← play_rename,reconnect]

theorem cut_physical {n : ℕ} (p : H → Local) (w : Word (Fin n) H) :
    physical (p ∘ (names w).get) (cut w) = physical p w := by
  have e (f : Fin (names w).length → H) (v : Word (Fin n) (Fin (names w).length)) :
      physical (p ∘ f) v = physical p (rename f v) := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      change emit (p ∘ f) a ++ physical (p ∘ f) v =
        emit p (renameEvent f a) ++ physical p (rename f v)
      rw [ih]
      cases a <;> rfl
  rw [e,reconnect]

end QatlibQuantumCircuits.CnotHoles23
