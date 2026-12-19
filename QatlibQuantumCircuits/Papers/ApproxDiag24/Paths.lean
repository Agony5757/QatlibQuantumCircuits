module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup

/-!
# Paths, one-step growth and rotation at a chord

All relations are on vertices. The prefix through the pivot is retained
when the suffix is reversed.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.Path

variable {α : Type*} {R : α → α → Prop} {p q : List α} {x y z : α}

def Valid (R : α → α → Prop) (p : List α) := p.Nodup ∧ p.IsChain R

structure Grows (p q : List α) (x : α) : Prop where
  start : q.head? = p.head?
  finish : q.getLast? = some x
  fresh : x ∉ p
  entries : ∀ y, y ∈ q ↔ y ∈ p ∨ y = x
  length : q.length = p.length + 1

theorem Grows.keeps (h : Grows p q x) : p ⊆ q :=
  fun y hy => (h.entries y).mpr (.inl hy)

theorem snoc (h : Valid R p) (hz : p.getLast? = some z) (he : R z x) (hx : x ∉ p) :
    Valid R (p ++ [x]) ∧ Grows p (p ++ [x]) x := by
  have hn : p ≠ [] := fun e => by simp [e] at hz
  refine ⟨⟨?_,h.2.append (by simp) ?_⟩,?_,by simp,hx,by simp,by simp⟩
  · simp [List.nodup_append,h.1]
    exact fun i hi he => hx (he ▸ hi)
  · simpa [hz] using he
  · cases p with
    | nil => contradiction
    | cons a l => rfl

theorem rotate (sym : ∀ {a b}, R a b → R b a) {l r : List α} {a b : α}
    (h : Valid R (l ++ [a] ++ b::r)) (hz : (b::r).getLast? = some z)
    (chord : R a z) (next : R b x) (fresh : x ∉ l ++ [a] ++ b::r) :
    Valid R (l ++ [a] ++ (b::r).reverse ++ [x]) ∧
    Grows (l ++ [a] ++ b::r) (l ++ [a] ++ (b::r).reverse ++ [x]) x := by
  obtain ⟨hd,hc⟩ := h
  obtain ⟨h₁,h₂,hdj⟩ := List.nodup_append.mp hd
  obtain ⟨ha,hb,_⟩ := List.isChain_append.mp hc
  have hv : Valid R (l ++ [a] ++ (b::r).reverse) := by
    refine ⟨h₁.append (List.nodup_reverse.mpr h₂) (List.disjoint_reverse_right.mpr ?_),ha.append ?_ ?_⟩
    · exact fun i hi hj => hdj i hi i hj rfl
    · exact List.isChain_reverse.mpr (hb.imp (fun {_ _} h => sym h))
    · rw [List.getLast?_append,List.head?_reverse,hz]
      simpa using chord
  have hm : x ∉ l ++ [a] ++ (b::r).reverse := by simpa only [List.mem_append,List.mem_reverse] using fresh
  obtain ⟨hvalid,hg⟩ := snoc hv (by rw [List.getLast?_append,List.getLast?_reverse]; rfl) next hm
  refine ⟨hvalid,hg.start.trans ?_,hg.finish,fresh,?_,?_⟩
  · cases l <;> simp
  · intro i
    rw [hg.entries]
    simp only [List.mem_append,List.mem_reverse]
  · rw [hg.length]
    simp

end QatlibQuantumCircuits.ApproxDiag24.Path
