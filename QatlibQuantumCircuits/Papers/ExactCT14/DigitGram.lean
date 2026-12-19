module

public import QatlibQuantumCircuits.Papers.ExactCT14.Classify

/-!
# Short identities from the second and third digits

Two equal columns of binary weight two impose a common phase correction on the
corresponding two rows. The same correction also aligns any zero column. The
four-slot inner products here refer to numerators, after denominator clearing.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14.Four

abbrev Residues := S → S → Digits

/-- Binary support of a three-digit array. -/
def low (r : Residues) : Grid := fun i j => (r i j).a

/-- Full inner-product conditions in both directions. -/
structure Conditions (r : Residues) : Prop where
  rows : Orthogonal r
  cols : Orthogonal (Function.swap r)

variable {r : Residues}

theorem Conditions.transpose (h : Conditions r) : Conditions (Function.swap r) :=
  ⟨h.cols,h.rows⟩

theorem Conditions.even (h : Conditions r) : EvenGram (low r) :=
  fun i j => (h.rows i j).1

/-- Inner products are unchanged by reindexing the four positions. -/
theorem permute_gram (h : Orthogonal r) (p q : Equiv.Perm S) :
    Orthogonal (fun i j => r (p i) (q j)) := by
  intro i j
  have e := h (p i) (p j)
  refine ⟨(Fintype.sum_equiv q _ (fun l => (r (p i) l).a * (r (p j) l).a)
    (fun _ => rfl)).trans e.1, ?_, ?_⟩
  · exact (Fintype.sum_equiv q _ (fun l => (r (p i) l).a * (r (p j) l).b +
      (r (p i) l).b * (r (p j) l).a) (fun _ => rfl)).trans e.2.1
  · exact (Fintype.sum_equiv q _ (fun l => (r (p i) l).a * (r (p j) l).c +
      (r (p i) l).b * (r (p j) l).b + ((r (p i) l).b + (r (p i) l).c) * (r (p j) l).a)
        (fun _ => rfl)).trans e.2.2

theorem Conditions.permute (h : Conditions r) (p q : Equiv.Perm S) :
    Conditions (fun i j => r (p i) (q j)) :=
  ⟨permute_gram h.rows p q, permute_gram h.cols q p⟩

/-- Phase alignment of the leading two digits of a pair. -/
def Ready (r : Residues) (i j : S) (b : F) : Prop :=
  ∀ l, (r i l).a = (r j l).a ∧ (r i l).b + b*(r i l).a = (r j l).b

/-- Common leading digit of the two output entries. -/
def output (r : Residues) (i j : S) (b c : F) (l : S) : F :=
  (r i l).c + b*(r i l).b + c*(r i l).a + (r j l).c

/-- The coefficient of δ in a column inner product. -/
theorem col_second (h : Conditions r) (i j : S) :
    ∑ l, ((r l i).a*(r l j).b + (r l i).b*(r l j).a) = 0 :=
  (h.cols i j).2.1

/-- The coefficient of δ² in a column inner product. -/
theorem col_third (h : Conditions r) (i j : S) :
    ∑ l, ((r l i).a*(r l j).c + (r l i).b*(r l j).b +
      ((r l i).b+(r l i).c)*(r l j).a) = 0 :=
  (h.cols i j).2.2

private theorem self_product (x y z : F) :
    x*z + y*y + (y+z)*x = y*(1+x) := by
  have := bit_idem y
  grind

/-- The second digits in the positions with zero leading digit sum to zero. -/
theorem col_self (h : Conditions r) (i : S) :
    ∑ l, (r l i).b * (1 + (r l i).a) = 0 := by
  simpa only [self_product] using col_third h i i

/-- A column with leading ones exactly in the first pair. -/
def Top (r : Residues) (l : S) : Prop :=
  (r 0 l).a = 1 ∧ (r 1 l).a = 1 ∧ (r 2 l).a = 0 ∧ (r 3 l).a = 0

/-- The first phase bit that matches column zero. -/
def matchB (r : Residues) : F := (r 0 0).b + (r 1 0).b

/-- The second phase bit that matches column zero. -/
def matchC (r : Residues) : F := (r 0 0).c + matchB r * (r 0 0).b + (r 1 0).c

theorem top_tail (h : Conditions r) {l : S} (t : Top r l) : (r 2 l).b = (r 3 l).b := by
  obtain ⟨e,f,g,i⟩ := t
  have u := col_self h l
  rw [Fin.sum_univ_four,e,f,g,i] at u
  grind

/-- Align every column having the same two leading ones, using only the bits
read in column zero. -/
theorem align_top (h : Conditions r) (t : Top r 0) (l : S) (u : Top r l) :
    (r 0 l).b + matchB r * (r 0 l).a = (r 1 l).b ∧
    output r 0 1 (matchB r) (matchC r) l = 0 := by
  have e := col_second h 0 l
  have f := col_third h 0 l
  have g := top_tail h t
  have k := top_tail h u
  obtain ⟨a,b,c,d⟩ := t
  obtain ⟨v,w,x,y⟩ := u
  simp only [Fin.sum_univ_four,a,b,c,d,v,w,x,y,g,k] at e f
  have h0 := bit_idem (r 0 0).b
  have h1 := bit_idem (r 1 0).b
  unfold output matchC matchB
  grind

/-- A zero column matches in all three digits under the very same correction. -/
theorem align_zero (h : Conditions r) (t : Top r 0) (l : S)
    (u : ∀ i, (r i l).a = 0) :
    (r 0 l).b + matchB r * (r 0 l).a = (r 1 l).b ∧
    output r 0 1 (matchB r) (matchC r) l = 0 := by
  have e := col_second h 0 l
  have f := col_third h 0 l
  have g := top_tail h t
  have k := col_self h l
  obtain ⟨a,b,c,d⟩ := t
  simp only [Fin.sum_univ_four,a,b,c,d,u,g] at e f k
  unfold output matchC matchB
  rw [u]
  grind

end QatlibQuantumCircuits.ExactCT14.Four
