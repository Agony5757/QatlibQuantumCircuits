module

public import QatlibQuantumCircuits.Papers.ExactCT14.Patterns

/-!
# The five nonzero residue cases

The only remaining choices for a paired array are four bits. Permuting the
two pairs in each direction puts them into the six oriented patterns.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14.Four

/-- Independent row and column permutations into one of the normal forms. -/
def Fits (A : Grid) (s : Shape) : Prop :=
  ∃ p q : Equiv.Perm S, ∀ i j, A (p i) (q j) = s.grid i j

private def rot : Equiv.Perm S := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

private theorem classify_blocks (a b c d : F) :
    (∀ i j, blocks a b c d i j = 0) ∨ ∃ s, Fits (blocks a b c d) s := by
  let id : Equiv.Perm S := Equiv.refl _
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;>
    rcases cases_bit c with rfl|rfl <;> rcases cases_bit d with rfl|rfl
  · left; decide
  · exact .inr ⟨.small,rot,rot,by decide⟩
  · exact .inr ⟨.small,rot,id,by unfold id; decide⟩
  · exact .inr ⟨.wide,rot,id,by unfold id; decide⟩
  · exact .inr ⟨.small,id,rot,by unfold id; decide⟩
  · exact .inr ⟨.tall,id,rot,by unfold id; decide⟩
  · exact .inr ⟨.diagonal,id,rot,by unfold id; decide⟩
  · exact .inr ⟨.corner,id,rot,by unfold id; decide⟩
  · exact .inr ⟨.small,id,id,by unfold id; decide⟩
  · exact .inr ⟨.diagonal,id,id,by unfold id; decide⟩
  · exact .inr ⟨.tall,id,id,by unfold id; decide⟩
  · exact .inr ⟨.corner,id,id,by unfold id; decide⟩
  · exact .inr ⟨.wide,id,id,by unfold id; decide⟩
  · exact .inr ⟨.corner,rot,rot,by decide⟩
  · exact .inr ⟨.corner,rot,id,by unfold id; decide⟩
  · exact .inr ⟨.full,id,id,by unfold id; decide⟩

/-- A nonzero self-orthogonal support with self-orthogonal columns has one of
the five shapes up to transpose. The wide shape and its transpose are separate. -/
theorem classify {A : Grid} (h : EvenGram A) (g : EvenGram (Function.swap A))
    (ne : ¬ ∀ i j, A i j = 0) : ∃ s, Fits A s := by
  obtain ⟨p,q,a,b,c,d,hpq⟩ := to_blocks h g
  obtain he|⟨s,u,v,hs⟩ := classify_blocks a b c d
  · exfalso
    apply ne
    intro i j
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨j,rfl⟩ := q.surjective j
    rw [hpq,he]
  · exact ⟨s,u.trans p,v.trans q,fun i j => (hpq _ _).trans (hs i j)⟩

/-- A missing row and a missing column force pattern (i). -/
theorem classify_small {A : Grid} (h : EvenGram A) (g : EvenGram (Function.swap A))
    (ne : ¬ ∀ i j, A i j = 0) (zr : ∃ i, ∀ j, A i j = 0) (zc : ∃ j, ∀ i, A i j = 0) :
    Fits A .small := by
  obtain ⟨s,p,q,hs⟩ := classify h g ne
  obtain ⟨r,hr⟩ := zr
  obtain ⟨c,hc⟩ := zc
  have er : ∃ i, ∀ j, s.grid i j = 0 := by
    obtain ⟨i,rfl⟩ := p.surjective r
    exact ⟨i,fun j => (hs i j).symm.trans (hr _)⟩
  have ec : ∃ j, ∀ i, s.grid i j = 0 := by
    obtain ⟨j,rfl⟩ := q.surjective c
    exact ⟨j,fun i => (hs i j).symm.trans (hc _)⟩
  have e : s = .small := by
    cases s <;> first | rfl | exact absurd er (by decide) | exact absurd ec (by decide)
  exact e ▸ (show Fits A s from ⟨p,q,hs⟩)

end QatlibQuantumCircuits.ExactCT14.Four
