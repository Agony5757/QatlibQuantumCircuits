module

public import QatlibQuantumCircuits.Papers.ExactCT14.Progress
import Mathlib.Tactic.FinCases

/-!
# Reduction of the four nonuniform shapes

The diagonal shape can send both cleared rows into the other pair of columns.
That move opens an empty column even when the number of ones stays unchanged.
In the corner shape correcting the two full rows suffices directly.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14.Four

variable {r : Residues}

private theorem sparse_move (h : Conditions r) (t : Top r 0)
    (g : ∀ l, Top r l ∨ ∀ i, (r i l).a = 0) : CanMove r := by
  have hmatch (l : S) : (r 0 l).a = (r 1 l).a ∧
      (r 0 l).b + matchB r * (r 0 l).a = (r 1 l).b ∧
      output r 0 1 (matchB r) (matchC r) l = 0 := by
    obtain hl|hl := g l
    · exact ⟨hl.1.trans hl.2.1.symm, align_top h t l hl⟩
    · exact ⟨(hl _).trans (hl _).symm, align_zero h t l hl⟩
  exact strict_move 0 1 (matchB r) (matchC r) (by decide)
    (fun l => ⟨(hmatch l).1,(hmatch l).2.1⟩)
    (fun l _ => (hmatch l).2.2) ⟨0,t.1,(hmatch 0).2.2⟩

private theorem move_small (h : Conditions r) (e : low r = Shape.small.grid) : CanMove r := by
  have a (i j : S) : (r i j).a = Shape.small.grid i j := congrFun (congrFun e i) j
  apply sparse_move h
  · unfold Top; simp only [a]; decide
  · simp only [Top,a]
    decide

private theorem move_wide (h : Conditions r) (e : low r = Shape.wide.grid) : CanMove r := by
  have a (i j : S) : (r i j).a = Shape.wide.grid i j := congrFun (congrFun e i) j
  apply sparse_move h
  · unfold Top; simp only [a]; decide
  · simp only [Top,a]
    decide

private theorem bottom (h : Conditions r) (l : S) (e : (r 0 l).a = 0)
    (f : (r 1 l).a = 0) (g : (r 2 l).a = 1) (k : (r 3 l).a = 1) :
    (r 0 l).b = (r 1 l).b := by
  have s := col_self h l
  rw [Fin.sum_univ_four,e,f,g,k] at s
  grind

private def remainder (x y : F) : Grid :=
  ![![0,0,x,y], ![0,0,x,y], pair 0 1, pair 0 1]

private theorem diagonal_drop : ∀ x y, height (remainder x y) < height Shape.diagonal.grid :=
  by decide

private theorem move_diagonal (h : Conditions r) (e : low r = Shape.diagonal.grid) :
    CanMove r := by
  have a (i j : S) : (r i j).a = Shape.diagonal.grid i j := congrFun (congrFun e i) j
  have t : Top r 0 := by unfold Top; simp only [a]; decide
  have u : Top r 1 := by unfold Top; simp only [a]; decide
  obtain ⟨m0,z0⟩ := align_top h t 0 t
  obtain ⟨m1,z1⟩ := align_top h t 1 u
  have m2 := bottom h 2 (a 0 2) (a 1 2) (a 2 2) (a 3 2)
  have m3 := bottom h 3 (a 0 3) (a 1 3) (a 2 3) (a 3 3)
  refine ⟨0,1,matchB r,matchC r,by decide,⟨0,t.1⟩,?_,?_⟩
  · intro l
    fin_cases l
    · exact ⟨t.1.trans t.2.1.symm,m0⟩
    · exact ⟨u.1.trans u.2.1.symm,m1⟩
    · change (r 0 2).a = (r 1 2).a ∧ _
      simp [a,Shape.grid,blocks,pair,m2]
    · change (r 0 3).a = (r 1 3).a ∧ _
      simp [a,Shape.grid,blocks,pair,m3]
  · let f := output r 0 1 (matchB r) (matchC r)
    have he : after r 0 1 (matchB r) (matchC r) = remainder (f 2) (f 3) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [after,a,Shape.grid,blocks,pair,remainder,f,z0,z1]
    rw [he,e]
    exact diagonal_drop _ _

private theorem move_corner (h : Conditions r) (e : low r = Shape.corner.grid) :
    CanMove r := by
  have a (i j : S) : (r i j).a = Shape.corner.grid i j := congrFun (congrFun e i) j
  have m2 := bottom h 2 (a 0 2) (a 1 2) (a 2 2) (a 3 2)
  have m3 := bottom h 3 (a 0 3) (a 1 3) (a 2 3) (a 3 3)
  have c02 := col_second h 0 2
  have c12 := col_second h 1 2
  have c03 := col_second h 0 3
  simp [Fin.sum_univ_four,a,Shape.grid,blocks,pair] at c02 c12 c03
  apply full_move 2 3 ((r 2 0).b + (r 3 0).b) (by decide)
  · intro l
    rw [a,a]
    fin_cases l <;> simp [Shape.grid,blocks,pair] <;> grind
  · simp only [a]; decide

/-- All shapes except the full and transposed cases admit a row move. -/
theorem block_move (h : Conditions r) (s : Shape) (e : low r = s.grid)
    (ht : s ≠ .tall) (hf : s ≠ .full) : CanMove r := by
  cases s with
  | small => exact move_small h e
  | wide => exact move_wide h e
  | tall => contradiction
  | diagonal => exact move_diagonal h e
  | corner => exact move_corner h e
  | full => contradiction

end QatlibQuantumCircuits.ExactCT14.Four
