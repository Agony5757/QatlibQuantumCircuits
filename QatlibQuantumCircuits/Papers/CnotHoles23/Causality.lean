module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Extractibility
public import QatlibQuantumCircuits.Papers.CnotHoles23.Composition

/-!
# The causal condition of a cut parity matrix

Among any nonempty subset of the holes, take the latest in the original
chronology. Its new input has no forward entry in an earlier saved output,
and no inverse row coefficient there either. This remains true for every
subset after live-row operations.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit GraphCnot23 Matrix

variable {V H : Type*}

def Causal (e : Frame V H) (P N : Mat (V ⊕ H)) (s : Finset H) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∃ h ∈ t, ∀ k ∈ t,
    Sum.inr h ≠ saved e k ∧ Separated P N (.inr h) (saved e k)

theorem live_ne_saved (e : Frame V H) (i : V) (h : H) : live e i ≠ saved e h := by
  simp [live,saved]

variable [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H]

def inverseParity (w : Word V H) := circuitParity (temporal 1 w).reverse

theorem backward (w : Word V H) :
    parity w * inverseParity w = 1 ∧ inverseParity w * parity w = 1 := by
  exact ⟨by simpa only [parity,inverseParity,List.reverse_reverse] using circuitParity_rev_mul (temporal 1 w).reverse,
    circuitParity_rev_mul _⟩

theorem Causal.preserve {e : Frame V H} {P N : Mat (V ⊕ H)} {s : Finset H}
    (hc : Causal e P N s) (A B : Mat V) :
    Causal e (extendRows e A * P) (N * extendRows e B) s := by
  intro t ht hn
  obtain ⟨h,hh,he⟩ := hc t ht hn
  exact ⟨h,hh,fun k hk => ⟨(he k hk).1,(he k hk).2.update (saved_fixed _ _ _)
    (saved_fixed _ _ _)⟩⟩

omit [DecidableEq H] [DecidableEq V] [Fintype V] [Fintype H] in
theorem Causal.restrict {e f : Frame V H} {P N : Mat (V ⊕ H)} {s t : Finset H}
    (hc : Causal e P N s) (hs : t ⊆ s) (he : ∀ k ∈ t, saved f k = saved e k) :
    Causal f P N t := by
  intro r hr hn
  obtain ⟨h,hh,hk⟩ := hc r (hr.trans hs) hn
  refine ⟨h,hh,fun k hm => ?_⟩
  rw [he k (hr hm)]
  exact hk k hm

theorem parity_append_gate (w : Word V H) (g : Cnot V) :
    parity (w++[.cx g]) = extendRows (finish 1 w) g.parity * parity w ∧
    inverseParity (w++[.cx g]) = inverseParity w * extendRows (finish 1 w) g.parity := by
  simp only [parity,inverseParity,temporal_append,temporal,List.reverse_append,
    circuitParity_append]
  simp [circuitParity,address_parity]

theorem causal_cut (w : Word V H) (hw : Once w) :
    Causal (finish 1 w) (parity w) (inverseParity w) (names w).toFinset := by
  induction w using List.reverseRecOn with
  | nil =>
    intro t ht hn
    obtain ⟨h,hh⟩ := hn
    simpa [names,cuts] using ht hh
  | append_singleton u a ih =>
    have hn := List.nodup_append.mp (show (names u ++ names [a]).Nodup by
      rw [← names_append];exact hw)
    have hc := ih hn.1
    cases a with
    | cx g =>
      rw [finish_append,finish,finish,(parity_append_gate u g).1,(parity_append_gate u g).2,
        names_append,show names ([Event.cx g] : Word V H) = [] from rfl,List.append_nil]
      exact hc.preserve _ _
    | hole i h =>
      have hh : h ∉ names u := fun m => hn.2.2 h m h (by simp [names,cuts]) rfl
      have hp : parity (u++[.hole i h]) = parity u := by simp [parity,temporal_append,temporal]
      have hq : inverseParity (u++[.hole i h]) = inverseParity u := by
        simp [inverseParity,temporal_append,temporal]
      rw [hp,hq,finish_append,finish,finish,names_append,
        show names ([Event.hole i h] : Word V H) = [h] from rfl]
      intro t ht hne
      by_cases hm : h ∈ t
      · refine ⟨h,hm,fun k _ => ?_⟩
        have he : Sum.inr h ≠ saved (advance (finish 1 u) i h) k := by
          rw [← (newly_exposed u i hh).1]
          exact live_ne_saved _ _ _
        have hf : Fixed (parity u) (.inr h) := unused_fixed u 1 hh
        exact ⟨he,hf.separated (hf.invert (backward u).1 (backward u).2) he⟩
      · have hs : t ⊆ (names u).toFinset := by
          intro k hk
          have e := ht hk
          have hn : k ≠ h := by intro x;subst k;contradiction
          simpa [hn] using e
        exact (hc.restrict (f:=advance (finish 1 u) i h) hs (by
          intro k hk
          exact (saved_advance _ _ _ _).trans (ite_eq_right (by rintro rfl; contradiction))))
          t (Finset.Subset.refl _) hne

end QatlibQuantumCircuits.CnotHoles23
