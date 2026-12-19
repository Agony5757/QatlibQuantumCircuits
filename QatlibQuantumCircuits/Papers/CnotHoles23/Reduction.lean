module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Retire
public import QatlibQuantumCircuits.Papers.GreedyCnot22.RowElimination

/-!
# A trace of available-row elimination and its reversal

A trace stores its reconstruction in chronological order. Its last step
isolates the latest fresh endpoint with a list of legal logical row
operations and exposes the predecessor. After all cuts are removed, the
base case performs an ordinary RowCol elimination in a connected order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open Matrix BinaryCircuit GraphCnot23 SimpleGraph

variable {V H : Type*}

def block (gs : List (Cnot V)) : Word V H := gs.map Event.cx

@[simp] theorem cuts_block (gs : List (Cnot V)) : cuts (block (H:=H) gs) = [] := by
  induction gs <;> simp_all [cuts,block]

@[simp] theorem cnotList_block (gs : List (Cnot V)) : cnotList (block (H:=H) gs) = gs := by
  induction gs <;> simp_all [cnotList,block]

theorem same_frame [DecidableEq V] [DecidableEq H] {u v : Word V H} (e : Frame V H)
    (h : cuts u = cuts v) : finish e u = finish e v := by
  have step (w : Word V H) (f : Frame V H) :
      finish f w = (cuts w).foldl (fun a p => advance a p.1 p.2) f := by
    induction w generalizing f with
    | nil => rfl
    | cons g w ih =>
      cases g with
      | cx _ => exact ih f
      | hole i k => exact ih (advance f i k)
  rw [step,step,h]

variable [DecidableEq V] [DecidableEq H]

@[simp] theorem finish_block (e : Frame V H) (gs : List (Cnot V)) :
    finish e (block gs) = e := by
  exact same_frame (v:=[]) e (cuts_block gs)

@[simp] theorem temporal_block (e : Frame V H) (gs : List (Cnot V)) :
    temporal e (block gs) = gs.map (address e) := by
  induction gs <;> simp_all [temporal,block]

def restoreStep (w : Word V H) (i : V) (h : H) (gs : List (Cnot V)) : Word V H :=
  w ++ [.hole i h] ++ block gs.reverse

omit [DecidableEq V] [DecidableEq H] in
theorem cuts_step (w : Word V H) (i : V) (h : H) (gs : List (Cnot V)) :
    cuts (restoreStep w i h gs) = cuts w ++ [(i,h)] := by
  rw [restoreStep,cuts_append,cuts_block,List.append_nil,cuts_append]
  rfl

variable [Fintype V] [Fintype H] {G : SimpleGraph V}

/-- The actual logical address map used in the rectangular reduction. -/
def exposed (w : Word V H) (i : V) (h : H) : Frame V H := advance (finish 1 w) i h

omit [Fintype V] [Fintype H] in
theorem newly_exposed (w : Word V H) (i : V) {h : H} (hh : h ∉ names w) :
    live (exposed w i h) i = Sum.inr h ∧ saved (exposed w i h) h = live (finish 1 w) i := by
  rw [exposed,live_advance,saved_advance,ite_eq_left rfl,ite_eq_left rfl,fresh_port _ _ hh]
  exact ⟨rfl,rfl⟩

theorem step_parity (w : Word V H) (i : V) (h : H) (gs : List (Cnot V)) :
    parity (restoreStep w i h gs) =
      extendRows (exposed w i h) (circuitParity gs.reverse) * parity w := by
  simp only [restoreStep,parity,temporal_append,temporal_block,finish_append,finish,
    temporal,List.append_nil,circuitParity_append,address_word,exposed]

/-- The order and number of row operations within each successful step are
unrestricted. A pivot must be isolated in the full temporal matrix. -/
inductive Reduction (G : SimpleGraph V) : Mat (V ⊕ H) → Word V H → Prop
  | base {M : Mat V} {gs : List (Cnot V)} {l : List V}
      (order : KeyOrder G Finset.univ l) (trace : Elimination G l M gs) :
      Reduction G (extendRows 1 M) (block gs.reverse)
  | retire {P : Mat (V ⊕ H)} {w : Word V H} {i : V} {h : H} {gs : List (Cnot V)}
      (fresh : h ∉ names w)
      (edges : OnEdges G Finset.univ gs)
      (fixed : Fixed (extendRows (exposed w i h) (circuitParity gs) * P) (.inr h))
      (next : Reduction G (extendRows (exposed w i h) (circuitParity gs) * P) w) :
      Reduction G P (restoreStep w i h gs)

/-- A complete backward elimination implements precisely the given temporal
matrix. Every emitted CNOT uses a physical edge and every hole occurs once. -/
theorem Reduction.correct {P : Mat (V ⊕ H)} {w : Word V H} (r : Reduction G P w) :
    parity w = P ∧ Once w ∧ OnEdges G Finset.univ (cnotList w) := by
  induction r with
  | @base M gs l order trace =>
    obtain ⟨hedge,hid,_⟩ := trace.correct
    refine ⟨?_,by simp [Once,names],?_⟩
    · rw [parity,temporal_block,address_word,GreedyCnot22.reverse_synthesizes gs M hid]
    · rw [cnotList_block]
      exact hedge.reverse.mono (Finset.subset_univ _)
  | @retire P w i h gs fresh edges _ _ ih =>
    obtain ⟨hp,ho,he⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rw [step_parity,hp,← Matrix.mul_assoc,← extend_mul,circuitParity_rev_mul,extend_one,one_mul]
    · rw [Once,names,cuts_step,List.map_append,List.nodup_append]
      refine ⟨ho,by simp,?_⟩
      simpa [List.disjoint_iff_ne,names] using (show ∀ a ∈ names w, a ≠ h by
        intro a ha e; exact fresh (e ▸ ha))
    · rw [restoreStep,cnotList_append,cnotList_block,cnotList_append]
      change OnEdges _ _ ((cnotList w ++ []) ++ gs.reverse)
      rw [List.append_nil]
      exact he.append edges.reverse

end QatlibQuantumCircuits.CnotHoles23
