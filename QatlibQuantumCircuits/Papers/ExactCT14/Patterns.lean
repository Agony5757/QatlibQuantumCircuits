module

public import QatlibQuantumCircuits.Papers.ExactCT14.UnitaryDigits
import Mathlib.Tactic.FinCases

/-!
# Normal forms of the binary support

At most four positions are needed. We allow a zero padding outside the actual
index type. Orthogonality forces the columns to occur in identical pairs after
a column permutation. A second normalization of the two remaining columns gives
the five cases of §3.7 and the transpose of the second case.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14

namespace Four

/-- Four slots, some of which may be unused. -/
abbrev S := Fin 4

/-- A binary array. -/
abbrev Grid := S → S → F

/-- A row repeated in pairs. -/
def pair (a b : F) : S → F := ![a,a,b,b]

/-- Four constant two-by-two blocks. -/
def blocks (a b c d : F) : Grid :=
  ![pair a b, pair a b, pair c d, pair c d]

/-- Nonzero patterns up to independent permutations. -/
inductive Shape
  | small | wide | tall | diagonal | corner | full
  deriving DecidableEq

/-- Patterns (i) through (v), with both orientations of (ii). -/
def Shape.grid : Shape → Grid
  | .small => blocks 1 0 0 0
  | .wide => blocks 1 1 0 0
  | .tall => blocks 1 0 1 0
  | .diagonal => blocks 1 0 0 1
  | .corner => blocks 1 0 1 1
  | .full => blocks 1 1 1 1

/-- The part of scaled orthogonality used for classification. -/
def EvenGram (A : Grid) : Prop := ∀ i j, ∑ l, A i l * A j l = 0

variable {A : Grid}

theorem EvenGram.permute (h : EvenGram A) (p q : Equiv.Perm S) :
    EvenGram (fun i j => A (p i) (q j)) := by
  intro i j
  rw [Equiv.sum_comp q (fun l => A (p i) l * A (p j) l)]
  exact h _ _

theorem EvenGram.even (h : EvenGram A) (i : S) : ∑ j, A i j = 0 := by
  simpa only [bit_idem] using h i i

private theorem split_row (f : S → F) (he : ∑ j, f j = 0) :
    (∀ i j, f i = f j) ∨ ∃ q : Equiv.Perm S, ∀ j, f (q j) = pair 1 0 j := by
  rw [Fin.sum_univ_four] at he
  have first (a b c d : S) (q : Equiv.Perm S)
      (ha : f a = 1) (hb : f b = 1) (hc : f c = 0) (hd : f d = 0)
      (e : q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d) :
      ∃ q : Equiv.Perm S, ∀ j, f (q j) = pair 1 0 j := by
    obtain ⟨e0,e1,e2,e3⟩ := e
    refine ⟨q,fun j => ?_⟩
    fin_cases j <;> first | exact (congrArg f e0).trans ha | exact (congrArg f e1).trans hb |
      exact (congrArg f e2).trans hc | exact (congrArg f e3).trans hd
  rcases cases_bit (f 0) with h0|h0 <;> rcases cases_bit (f 1) with h1|h1 <;>
    rcases cases_bit (f 2) with h2|h2 <;> rcases cases_bit (f 3) with h3|h3 <;>
    rw [h0,h1,h2,h3] at he <;> try contradiction
  · left; intro i j; fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,h3]
  · exact Or.inr (first 2 3 0 1 ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) h2 h3 h0 h1 (by decide))
  · exact Or.inr (first 3 1 2 0 (Equiv.swap 0 3) h3 h1 h2 h0 (by decide))
  · exact Or.inr (first 2 1 0 3 (Equiv.swap 0 2) h2 h1 h0 h3 (by decide))
  · exact Or.inr (first 0 3 2 1 (Equiv.swap 1 3) h0 h3 h2 h1 (by decide))
  · exact Or.inr (first 0 2 1 3 (Equiv.swap 1 2) h0 h2 h1 h3 (by decide))
  · exact Or.inr (first 0 1 2 3 (Equiv.refl S) h0 h1 h2 h3 (by decide))
  · left; intro i j; fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,h3]

private theorem paired_of_witness (h : EvenGram A) (r : S) (hr : ∀ j, A r j = pair 1 0 j)
    (i : S) : A i 0 = A i 1 ∧ A i 2 = A i 3 := by
  have e := h.even i
  have g := h i r
  rw [Fin.sum_univ_four, hr, hr, hr, hr] at g
  change A i 0 * 1 + A i 1 * 1 + A i 2 * 0 + A i 3 * 0 = 0 at g
  rw [Fin.sum_univ_four] at e
  grind

/-- Every row can be put in paired form by a *single* column permutation. -/
theorem paired (h : EvenGram A) :
    ∃ q : Equiv.Perm S, ∀ i, A i (q 0) = A i (q 1) ∧ A i (q 2) = A i (q 3) := by
  by_cases hc : ∀ i j k, A i j = A i k
  · exact ⟨Equiv.refl S, fun i => ⟨hc i _ _, hc i _ _⟩⟩
  push Not at hc
  obtain ⟨i,j,k,hjk⟩ := hc
  obtain hconst | ⟨q,hq⟩ := split_row (A i) (h.even i)
  · exact (hjk (hconst j k)).elim
  exact ⟨q, paired_of_witness (h.permute (Equiv.refl S) q) i hq⟩

/-- The binary support consists of four constant blocks after reindexing. -/
theorem to_blocks (h : EvenGram A) (g : EvenGram (Function.swap A)) :
    ∃ (p q : Equiv.Perm S) (a b c d : F), ∀ i j, A (p i) (q j) = blocks a b c d i j := by
  obtain ⟨q,hq⟩ := paired h
  obtain ⟨p,hp⟩ := paired g
  refine ⟨p,q,A (p 0) (q 0),A (p 0) (q 2),A (p 2) (q 0),A (p 2) (q 2),?_⟩
  have r0 (j : S) : A (p 1) j = A (p 0) j := (hp j).1.symm
  have r2 (j : S) : A (p 3) j = A (p 2) j := (hp j).2.symm
  have c0 (i : S) : A i (q 1) = A i (q 0) := (hq i).1.symm
  have c2 (i : S) : A i (q 3) = A i (q 2) := (hq i).2.symm
  intro i j
  fin_cases i <;> fin_cases j <;> simp [r0,r2,c0,c2,blocks,pair]

end Four

end QatlibQuantumCircuits.ExactCT14
