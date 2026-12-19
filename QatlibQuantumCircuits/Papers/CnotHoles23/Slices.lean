module

public import QatlibQuantumCircuits.Papers.CnotHoles23.RoutedProgram
public import QatlibQuantumCircuits.Papers.GraphCnot23.CompiledSynthesis

/-!
# The naïve slice-and-build comparator

Cut immediately at each occurrence. Empty intervals are kept so that
there are exactly m+1 CNOT blocks for m holes. Interpretation goes through
the existing ordered plugging theorem and the physical CNOT bridge.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Slices

open BinaryCircuit Matrix

abbrev Parts (V H : Type*) := OrderedComb V (V × H)

variable {V H : Type*}

def flatten : Parts V H → Word V H
  | [] => []
  | .inl gs::s => block gs ++ flatten s
  | .inr (i,h)::s => .hole i h :: flatten s

def number : Parts V H → ℕ
  | [] => 0
  | .inl _::s => number s + 1
  | .inr _::s => number s

def split (gs : List (Cnot V)) : Word V H → Parts V H
  | [] => [.inl gs]
  | .cx g::w => split (gs++[g]) w
  | .hole i h::w => .inl gs :: .inr (i,h) :: split [] w

theorem recover (w : Word V H) (gs : List (Cnot V)) :
    flatten (split gs w) = block gs ++ w := by
  induction w generalizing gs with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => rw [split,ih];simp [block]
    | hole i h => rw [split,flatten,flatten,ih];rfl

theorem number_split (w : Word V H) (gs : List (Cnot V)) :
    number (split gs w) = (cuts w).length + 1 := by
  induction w generalizing gs with
  | nil => rfl
  | cons a w ih => cases a <;> simp [number,split,ih,cuts]

variable [DecidableEq V] [Fintype V]

theorem play_block (p : H → Local) (gs : List (Cnot V)) (ψ : Amplitudes V) :
    play p (block gs) ψ = blockAction gs ψ := by
  induction gs generalizing ψ with
  | nil => funext y; simp [block,play,blockAction,circuitParity]
  | cons g gs ih =>
    change play p (block gs) (ψ ∘ toggle g) = _
    rw [ih]
    funext y
    rw [blockAction,blockAction,List.reverse_cons,circuitParity_append,
      show circuitParity [g] = g.parity by simp [circuitParity],← mulVec_mulVec,
      Cnot.parity_mulVec]
    rfl

noncomputable def liftPlug (p : H → Local) (h : V × H) := localAction h.1 (p h.2)

theorem play_flatten (p : H → Local) (s : Parts V H) :
    play p (flatten s) = plug (liftPlug p) s := by
  funext ψ
  induction s generalizing ψ with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | inl gs => rw [flatten,play_append,play_block,ih,plug]
    | inr h => exact ih _

theorem unchanged {s t : Parts V H} (he : List.Forall₂ SameEntry s t) :
    cuts (flatten s) = cuts (flatten t) := by
  induction he with
  | nil => rfl
  | @cons a b u v h _ ih =>
    cases a <;> cases b
    · simp only [flatten,cuts_append,cuts_block,ih]
    · contradiction
    · contradiction
    · change _ = _ at h
      subst_vars
      simp only [flatten,cuts,List.filterMap_cons] at ih ⊢
      simp [ih]

variable {n : ℕ}

theorem equivalent {s t : Parts (Fin n) H} (he : List.Forall₂ SameEntry s t) (p : H → Local) :
    play p (flatten s) = play p (flatten t) := by
  rw [play_flatten,play_flatten,← runPlug_eq,← runPlug_eq,replace_compiled he]

end QatlibQuantumCircuits.CnotHoles23.Slices
