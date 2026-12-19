module

public import QatlibQuantumCircuits.Papers.CnotHoles23.OrderedTrace

/-!
# Uniform correctness for every completed available-row trace

The cut names can be emitted in a different order. The original terminal
numbering and the full temporal matrix suffice for equality after plugging.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.CnotHoles23.Frontier

open BinaryCircuit GraphCnot23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V H : Type*} [DecidableEq V] [Fintype V] [DecidableEq H] [Fintype H]
variable {G : SimpleGraph V} {d : Frontier V H} {i : V} {gs : List (Cnot V)}
  {v w : Word V H} {m : ℕ}

theorem names_back (hd : d.Healthy) (hv : Once v)
    (hm : (names v).toFinset = (d.next i gs).holes) :
    Once (d.rebuild i gs v) ∧ (names (d.rebuild i gs v)).toFinset = d.holes := by
  rw [next,pop,show (d.transform gs).point i = d.point i from rfl] at hm
  rw [rebuild]
  cases e : d.point i with
  | inl _ =>
    rw [e] at hm
    simpa [Once,names] using (show Once v ∧ (names v).toFinset = d.holes from ⟨hv,hm⟩)
  | inr h =>
    rw [e] at hm
    change (names v).toFinset = d.holes.erase h at hm
    have hn : h ∉ names v := by rw [← List.mem_toFinset,hm];simp
    have he : names (restoreStep v i h gs) = names v ++ [h] := by
      rw [names,cuts_step,List.map_append]; rfl
    change Once (restoreStep v i h gs) ∧ (names (restoreStep v i h gs)).toFinset = _
    rw [Once,he]
    constructor
    · refine List.nodup_append.mpr ⟨hv,List.nodup_singleton _,?_⟩
      intro a ha b hb eq
      rw [List.mem_singleton.mp hb] at eq
      exact hn (eq ▸ ha)
    · rw [List.toFinset_append,hm,show [h].toFinset = {h} by simp,Finset.union_comm,
        Finset.singleton_union,Finset.insert_erase (hd.live_hole e)]

theorem Trace.correct (t : Trace G d v m) (hd : d.Healthy) (hc : d.Compatible w) :
    Once v ∧ (names v).toFinset = d.holes ∧ finish 1 v = d.labels ∧ parity v = d.forward ∧
      OnEdges G Finset.univ (cnotList v) := by
  induction t with
  | @done d hz =>
    have h := hd.finished hz
    have hh := Finset.card_eq_zero.mp (Nat.add_eq_zero_iff.mp hz).2
    rw [h,hh, hc.finish hz]
    simp [Once,names,cuts,finish,parity,temporal,circuitParity,OnEdges,cnotList]
  | @turn d i gs v m f t ih =>
    obtain ⟨ho,hn,he,hp,hg⟩ := ih (f.healthy hd) (hc.next hd i gs)
    obtain ⟨ho',hn'⟩ := names_back hd ho hn
    refine ⟨ho',hn',rebuild_frame _ _ _ he,rebuild_parity _ _ _ he hp,?_⟩
    rw [rebuild_gates]
    exact hg.append (f.edges.reverse.mono (Finset.subset_univ _))

theorem Trace.uniform (t : Trace G (start w) v m) (hw : Once w) :
    m = Fintype.card V + (names w).length ∧ Once v ∧
    (names v).toFinset = (names w).toFinset ∧ finish 1 v = finish 1 w ∧
    parity v = parity w ∧ OnEdges G Finset.univ (cnotList v) ∧
    ∀ p : H → Local, play p v = play p w := by
  obtain ⟨ho,hn,he,hp,hg⟩ := t.correct (start_healthy hw) (compatible_start hw)
  have he' : finish 1 v = finish 1 w := he
  have hn' : (names v).toFinset = (names w).toFinset := hn
  refine ⟨?_,ho,hn',he',hp,hg,?_⟩
  · rw [t.length_eq (start_healthy hw),size,start]
    simp [List.toFinset_card_of_nodup hw]
  · exact replace_temporal ho hw (fun h => by rw [← List.mem_toFinset,hn',List.mem_toFinset])
      he' hp

theorem Trace.execution {n : ℕ} {G : SimpleGraph (Fin n)} {w v : Word (Fin n) H}
    (t : Trace G (start w) v m) (hw : Once w) (p : H → Local) (ψ : (Fin n → Bool) → ℂ) :
    Run 1 (physical p v) ψ = Run 1 (physical p w) ψ := by
  have h := (t.uniform hw).2.2.2.2.2.2 p
  rw [Qatlib.Concepts.CircuitLang.QueryWords.run_denote,
    Qatlib.Concepts.CircuitLang.QueryWords.run_denote,physical_eq p h]

theorem synthesize (hc : G.Preconnected) (w : Word V H) (hw : Once w) :
    ∃ v, Trace G (start w) v (Fintype.card V + (names w).length) ∧
      (cnotList v).length ≤ budget (Fintype.card V) (names w).length ∧
      OnEdges G Finset.univ (cnotList v) ∧ ∀ p : H → Local, play p v = play p w := by
  obtain ⟨v,t,hl⟩ := complete (start_healthy hw) (all_linked hc)
  obtain ⟨he,_,_,_,_,hg,hp⟩ := t.uniform hw
  refine ⟨v,he ▸ t,?_,hg,hp⟩
  simpa [start,List.toFinset_card_of_nodup hw] using hl

end QatlibQuantumCircuits.CnotHoles23.Frontier
