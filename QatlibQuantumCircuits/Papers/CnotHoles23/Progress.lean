module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Frontier

/-!
# Progress from every healthy connected frontier

A remaining hole has a ready live endpoint selected by causality. With
no remaining hole one can pick a non-cutting logical vertex. In either
case the new active graph is connected.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Frontier

open BinaryCircuit GraphCnot23 Matrix

variable {V H : Type*} [DecidableEq V] [Fintype V] [DecidableEq H] [Fintype H]
variable {d : Frontier V H} {G : SimpleGraph V}

theorem Healthy.separate (hd : d.Healthy) {x y : V ⊕ H} (hf : Fixed d.forward y) (hne : x ≠ y) :
    Separated d.forward d.backward x y := by
  have h := hf.invert hd.right hd.left
  rw [Separated,hf.1,h.2,one_apply_ne hne.symm,one_apply_ne hne]
  exact ⟨rfl,rfl⟩

theorem Healthy.ready (hd : d.Healthy) {i : V} (hi : i ∈ d.nodes)
    (h : ∀ k ∈ d.holes, Separated d.forward d.backward (d.point i) (saved d.labels k)) :
    Ready d.labels d.nodes d.forward d.backward (d.point i) := by
  intro y hy
  obtain ⟨a,rfl⟩ := d.labels.surjective y
  have hne : d.point i ≠ d.labels a :=
    fun he => hy (he ▸ (show d.point i ∈ active d.labels d.nodes from (live_mem _ _ _).mpr hi))
  cases a with
  | inl j =>
    have hn : j ∉ d.nodes := fun m => hy ((live_mem _ _ _).mpr m)
    exact hd.separate (hd.retired j hn).2 hne
  | inr k =>
    by_cases hm : k ∈ d.holes
    · exact h k hm
    · obtain ⟨he,hf⟩ := hd.missing k hm
      rw [← he] at hf
      exact hd.separate hf hne

/-- This holds after arbitrary previous successful extractions, including
permanent deletions, provided the relevant graph remains connected. -/
theorem Healthy.ready_hole (hd : d.Healthy) (hh : d.holes.Nonempty) :
    ∃ i ∈ d.nodes, ∃ h ∈ d.holes, d.point i = Sum.inr h ∧
      Ready d.labels d.nodes d.forward d.backward (d.point i) := by
  obtain ⟨h,hm,he⟩ := hd.causal _ (Finset.Subset.refl _) hh
  have hx (k : H) : Sum.inr h ≠ saved d.labels k := by
    by_cases hk : k ∈ d.holes
    · exact (he k hk).1
    rw [(hd.missing k hk).1]
    exact fun eq => hk (Sum.inr.inj eq ▸ hm)
  obtain ⟨i,hi⟩ := (available _ _).mp hx
  have ha : i ∈ d.nodes := by
    by_contra hn
    obtain ⟨j,hj⟩ := (hd.retired i hn).1
    have hbad : (Sum.inl j : V ⊕ H) = Sum.inr h := hj.symm.trans hi
    contradiction
  refine ⟨i,ha,h,hm,hi,hd.ready ha ?_⟩
  intro k hk
  change d.point i = Sum.inr h at hi
  rw [hi]
  exact (he k hk).2

theorem Healthy.finished (hd : d.Healthy) (hs : d.size = 0) : d.forward = 1 := by
  obtain ⟨hn,hh⟩ := Nat.add_eq_zero_iff.mp hs
  have h₁ := Finset.card_eq_zero.mp hn
  have h₂ := Finset.card_eq_zero.mp hh
  ext x y
  obtain ⟨a,rfl⟩ := d.labels.surjective x
  cases a with
  | inl i => exact congrFun (hd.retired i (by simp [h₁])).2.1 y
  | inr h =>
    obtain ⟨he,hf⟩ := hd.missing h (by simp [h₂])
    rw [← he] at hf
    exact congrFun hf.1 y

theorem Healthy.choose (hd : d.Healthy) (hc : Linked G d.nodes) (hne : d.size ≠ 0) :
    ∃ i ∈ d.nodes, Ready d.labels d.nodes d.forward d.backward (d.point i) ∧
      Linked G (d.pop i).nodes := by
  by_cases hs : d.holes.Nonempty
  · obtain ⟨i,hi,h,_,he,hr⟩ := hd.ready_hole hs
    exact ⟨i,hi,hr,by rw [Frontier.pop,he]; exact hc⟩
  · have h₀ : d.holes = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    obtain ⟨l,hl⟩ := key_order_exists hc
    obtain ⟨hn,he,hw⟩ := hl.correct hc
    cases l with
    | nil => exact (hne (by simp [size,← he,h₀])).elim
    | cons i l =>
      have hi : i ∈ d.nodes := by rw [← he]; simp
      refine ⟨i,hi,hd.ready hi (by simp [h₀]),?_⟩
      rw [Frontier.pop]
      cases eq : d.point i with
      | inr h => exact hc
      | inl j =>
        change Linked G (d.nodes.erase i)
        have hn' : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hn).1
        rw [← he,List.toFinset_cons,Finset.erase_insert hn']
        exact hw 1

/-- A full legal step, including the condition on the next vertex set. -/
structure Allowed (G : SimpleGraph V) (d : Frontier V H) (i : V) (gs : List (Cnot V)) : Prop where
  present : i ∈ d.nodes
  edges : OnEdges G d.nodes gs
  isolated : Fixed (action d.labels gs * d.forward) (d.point i)
  connected : Linked G (d.next i gs).nodes

theorem Healthy.progress (hd : d.Healthy) (hc : Linked G d.nodes) (hne : d.size ≠ 0) :
    ∃ i gs, Allowed G d i gs ∧ gs.length ≤ 4*(d.nodes.card-1) := by
  obtain ⟨i,hi,hr,hl⟩ := hd.choose hc hne
  obtain ⟨gs,hg,hb,hf⟩ := (extractible_iff hc hi hd.right hd.left).mp hr
  have he : (d.next i gs).nodes = (d.pop i).nodes := by
    simp only [Frontier.next,Frontier.pop,Frontier.transform,point]
    cases live d.labels i <;> rfl
  exact ⟨i,gs,⟨hi,hg,hf,by rw [he];exact hl⟩,hb⟩

end QatlibQuantumCircuits.CnotHoles23.Frontier
