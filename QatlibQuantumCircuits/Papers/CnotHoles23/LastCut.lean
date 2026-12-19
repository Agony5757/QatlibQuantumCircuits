module

public import QatlibQuantumCircuits.Papers.CnotHoles23.RoutedProgram
public import QatlibQuantumCircuits.Papers.CnotHoles23.EveryTrace

/-!
# Selecting a first temporal pivot

After the last cut only an ordinary CNOT suffix remains. Isolating its
logical row and column certifies extraction on the full temporal parity
matrix. The same graph stays available for the next step.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit GraphCnot23 Frontier Matrix

variable {V H : Type*} [DecidableEq V] [Fintype V] [DecidableEq H] [Fintype H]
  {G : SimpleGraph V}

theorem suffix_parity (w : Word V H) (gs : List (Cnot V)) :
    parity (w ++ block gs) = pending w (circuitParity gs) := by
  rw [parity,temporal_append,circuitParity_append,temporal_block,address_word]
  rfl

theorem last_cut (hc : G.Preconnected) (u : Word V H) (i : V) (h : H)
    (hh : h ∉ names u) (gs : List (Cnot V)) :
    let w := u ++ [.hole i h] ++ block gs
    let d := start w
    d.point i = Sum.inr h ∧
    ∃ rs, Allowed G d i rs ∧ rs.length ≤ 4 * (Fintype.card V - 1) := by
  intro w d
  have he : d.labels = exposed u i h := by
    change finish 1 (u ++ [.hole i h] ++ block gs) = _
    rw [finish_append,finish_block,finish_append,finish,finish];rfl
  have hx : d.point i = .inr h := by
    rw [point,he]; exact (newly_exposed u i hh).1
  obtain ⟨rs,edges,bound,_,e,hf⟩ := extract_latest hc u i hh (word_unit gs)
  refine ⟨hx,rs,⟨Finset.mem_univ _,edges,?_,?_⟩,bound⟩
  · change Fixed (action d.labels rs * parity (u ++ [.hole i h] ++ block gs)) (d.point i)
    rw [hx,action,he,suffix_parity,e]
    exact hf
  · rw [Frontier.next,Frontier.pop,show (d.transform rs).point i = .inr h from hx]
    exact all_linked hc

omit [Fintype V] [Fintype H] [DecidableEq H] in
theorem cut_and_reconnect (w : Word V H) (l : List (Fin (names w).length))
    (hl : l.Perm (names (cut w))) :
    Process (opened (cut w)) l (view (cut w) ∅) ∧
    rename (names w).get (cut w) = w ∧
    ∀ p : H → Local, play (p ∘ (names w).get) (cut w) = play p w :=
  ⟨(compose_all (cut_once w) l hl).1,reconnect w,fun p => cut_recovers p w⟩

end QatlibQuantumCircuits.CnotHoles23
