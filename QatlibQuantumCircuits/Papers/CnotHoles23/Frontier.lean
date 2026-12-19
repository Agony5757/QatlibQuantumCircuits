module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Causality

/-!
# State of the rectangular elimination

A hole retires a temporal input and immediately exposes its predecessor
at the same graph vertex. A logical input has no predecessor and deletes
its vertex. Inactive rows are still present for checking both directions.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open GraphCnot23 BinaryCircuit Matrix

structure Frontier (V H : Type*) where
  labels : Frame V H
  nodes : Finset V
  holes : Finset H
  forward : Mat (V ⊕ H)
  backward : Mat (V ⊕ H)

namespace Frontier

variable {V H : Type*}

def size (d : Frontier V H) := d.nodes.card + d.holes.card

def point (d : Frontier V H) (i : V) := live d.labels i

variable [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H]

def start (w : Word V H) : Frontier V H :=
  ⟨finish 1 w,Finset.univ,(names w).toFinset,parity w,inverseParity w⟩

structure Healthy (d : Frontier V H) : Prop where
  right : d.forward * d.backward = 1
  left : d.backward * d.forward = 1
  causal : Causal d.labels d.forward d.backward d.holes
  missing : ∀ h ∉ d.holes, saved d.labels h = Sum.inr h ∧ Fixed d.forward (.inr h)
  retired : ∀ i ∉ d.nodes, (∃ j, d.point i = .inl j) ∧ Fixed d.forward (d.point i)

theorem start_healthy {w : Word V H} (hw : Once w) : (start w).Healthy := by
  refine ⟨(CnotHoles23.backward w).1,(CnotHoles23.backward w).2,causal_cut w hw,?_,by simp [start]⟩
  intro h hh
  have hm : h ∉ names w := fun m => hh (List.mem_toFinset.mpr m)
  exact ⟨fresh_port _ _ hm,unused_fixed _ 1 hm⟩

def transform (d : Frontier V H) (gs : List (Cnot V)) : Frontier V H :=
  { d with
    forward := action d.labels gs * d.forward
    backward := d.backward * action d.labels gs.reverse }

def pop (d : Frontier V H) (i : V) : Frontier V H :=
  match d.point i with
  | .inl _ => { d with nodes := d.nodes.erase i }
  | .inr h => { d with labels := advance d.labels i h, holes := d.holes.erase h }

def next (d : Frontier V H) (i : V) (gs : List (Cnot V)) := (d.transform gs).pop i

variable {G : SimpleGraph V} {d : Frontier V H} {i : V} {gs : List (Cnot V)}

theorem Healthy.live_hole (hd : d.Healthy) {h : H} (he : d.point i = .inr h) : h ∈ d.holes := by
  by_contra hn
  exact live_ne_saved d.labels i h (he.trans (hd.missing h hn).1.symm)

theorem Healthy.transform (hd : d.Healthy) (hg : OnEdges G d.nodes gs) :
    (d.transform gs).Healthy := by
  have h₁ : action d.labels gs * d.forward * (d.backward * action d.labels gs.reverse) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc d.forward,hd.right,one_mul,(reverse_action _ _).2]
  have h₂ : d.backward * action d.labels gs.reverse * (action d.labels gs * d.forward) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (action d.labels gs.reverse),
      (reverse_action _ _).1,one_mul,hd.left]
  refine ⟨h₁,h₂,hd.causal.preserve _ _,?_,?_⟩
  · intro h hn
    obtain ⟨he,hf⟩ := hd.missing h hn
    exact ⟨he,(inactive_fixed d.labels hg (he ▸ saved_out _ _ h)).mul hf⟩
  · intro j hn
    obtain ⟨he,hf⟩ := hd.retired j hn
    exact ⟨he,(inactive_fixed (x:=live d.labels j) d.labels hg (by rw [live_mem]; exact hn)).mul hf⟩

theorem Healthy.pop (hd : d.Healthy) (hi : i ∈ d.nodes) (hp : Fixed d.forward (d.point i)) :
    (d.pop i).Healthy := by
  rw [Frontier.pop]
  cases he : d.point i with
  | inl a =>
    refine ⟨hd.right,hd.left,hd.causal,hd.missing,?_⟩
    intro j hj
    by_cases e : j=i
    · subst j; exact ⟨⟨a,he⟩,hp⟩
    exact hd.retired j (fun m => hj (Finset.mem_erase.mpr ⟨e,m⟩))
  | inr h =>
    have hk (k : H) (hne : k ≠ h) :
        saved (advance d.labels i h) k = saved d.labels k := by
      rw [saved_advance,ite_eq_right hne]
    refine ⟨hd.right,hd.left,hd.causal.restrict (Finset.erase_subset _ _)
      (fun k hm => hk k (Finset.mem_erase.mp hm).1),?_,?_⟩
    · intro k hm
      by_cases e : k=h
      · subst k
        rw [he] at hp
        exact ⟨(saved_advance _ _ _ _).trans ((ite_eq_left rfl).trans he),hp⟩
      obtain ⟨he',hf⟩ := hd.missing k (fun m => hm (Finset.mem_erase.mpr ⟨e,m⟩))
      exact ⟨(hk k e).trans he',hf⟩
    · intro j hm
      have hn : j ≠ i := by intro e; subst j; exact hm hi
      simp only [point,live_advance,ite_eq_right hn]
      exact hd.retired j hm

theorem Healthy.next (hd : d.Healthy) (hi : i ∈ d.nodes)
    (hg : OnEdges G d.nodes gs) (hf : Fixed (action d.labels gs * d.forward) (d.point i)) :
    (d.next i gs).Healthy := (hd.transform hg).pop hi hf

theorem Healthy.decrease (hd : d.Healthy) (hi : i ∈ d.nodes) (gs : List (Cnot V)) :
    (d.next i gs).size + 1 = d.size := by
  rw [Frontier.next,Frontier.pop,show (d.transform gs).point i = d.point i from rfl]
  cases he : d.point i with
  | inl _ =>
    simp only [size,Frontier.transform,Nat.add_right_comm _ _ 1,Finset.card_erase_add_one hi]
  | inr h =>
    simp only [size,Frontier.transform,Nat.add_assoc,Finset.card_erase_add_one (hd.live_hole he)]

end Frontier
end QatlibQuantumCircuits.CnotHoles23
