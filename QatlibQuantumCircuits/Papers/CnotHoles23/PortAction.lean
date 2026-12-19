module

public import QatlibQuantumCircuits.Papers.CnotHoles23.CompiledPlugging

/-!
# Logical and open actions of a CNOT comb

An event either applies a CNOT or cuts one logical wire at a named hole.
In the open register a cut exchanges the live bit with a fresh input.
The spare output then holds the bit entering the hole. These exchanges
describe port numbering only, with no physical swap in the plugged word.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit Matrix

abbrev F := ZMod 2
abbrev Bits (V : Type*) := V → F
abbrev Local := Matrix F F ℂ

inductive Event (V H : Type*) where
  | cx (g : Cnot V)
  | hole (i : V) (h : H)

abbrev Word (V H : Type*) := List (Event V H)

variable {V H : Type*}

def cuts (w : Word V H) : List (V × H) := w.filterMap fun
  | .cx _ => none
  | .hole i h => some (i,h)

def names (w : Word V H) := (cuts w).map Prod.snd

def Once (w : Word V H) : Prop := (names w).Nodup

@[simp] theorem cuts_append (w v : Word V H) : cuts (w ++ v) = cuts w ++ cuts v := by
  simp [cuts]

@[simp] theorem names_append (w v : Word V H) : names (w ++ v) = names w ++ names v := by
  simp [names]

def cnotList (w : Word V H) : List (Cnot V) := w.filterMap fun
  | .cx g => some g
  | .hole _ _ => none

@[simp] theorem cnotList_append (w v : Word V H) :
    cnotList (w ++ v) = cnotList w ++ cnotList v := by simp [cnotList]

theorem size_split (w : Word V H) : (cnotList w).length + (cuts w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [cuts,cnotList] at ih ⊢ <;> omega

variable [DecidableEq V]

def toggle (g : Cnot V) (x : Bits V) : Bits V :=
  Function.update x g.target (x g.target + x g.control)

variable [DecidableEq H]

abbrev Ports (V H : Type*) := Bits V × Bits H

def exchange (i : V) (h : H) (z : Ports V H) : Ports V H :=
  (Function.update z.1 i (z.2 h),Function.update z.2 h (z.1 i))

def move : Event V H → Ports V H → Ports V H
  | .cx g,z => (toggle g z.1,z.2)
  | .hole i h,z => exchange i h z

/-- Evaluate the inverse of the open basis permutation. -/
def back (w : Word V H) (z : Ports V H) := w.foldr move z

@[simp] theorem back_nil (z : Ports V H) : back [] z = z := rfl

@[simp] theorem back_cons (a : Event V H) (w : Word V H) (z : Ports V H) :
    back (a::w) z = move a (back w z) := rfl

theorem back_append (w v : Word V H) (z : Ports V H) :
    back (w++v) z = back w (back v z) := List.foldr_append

/-- A cut cannot affect an unused port. -/
theorem back_fresh (w : Word V H) (x : Bits V) (b : Bits H) {h : H} (hh : h ∉ names w)
    (c : F) : back w (x,Function.update b h c) =
    ((back w (x,b)).1,Function.update (back w (x,b)).2 h c) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => rw [back_cons,back_cons,ih hh];rfl
    | hole i k =>
      have hm : h ≠ k ∧ h ∉ names w := by simpa [names,cuts] using hh
      rw [back_cons,back_cons,ih hm.2,move,move,exchange,exchange]
      simp only [Function.update_of_ne hm.1.symm,Function.update_comm hm.1]

/-- A plug may be any complex 2 by 2 matrix. -/
noncomputable def localAction (i : V) (M : Local) (ψ : Amplitudes V) : Amplitudes V :=
  fun x => ∑ c : F, M (x i) c * ψ (Function.update x i c)

noncomputable def step (p : H → Local) (ψ : Amplitudes V) : Event V H → Amplitudes V
  | .cx g => ψ ∘ toggle g
  | .hole i h => localAction i (p h) ψ

noncomputable def play (p : H → Local) (w : Word V H) (ψ : Amplitudes V) :=
  w.foldl (step p) ψ

omit [DecidableEq H] in
theorem play_append (p : H → Local) (w v : Word V H) (ψ : Amplitudes V) :
    play p (w++v) ψ = play p v (play p w ψ) := List.foldl_append

end QatlibQuantumCircuits.CnotHoles23
