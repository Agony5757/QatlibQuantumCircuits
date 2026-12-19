module

public import QatlibQuantumCircuits.Papers.ExactCT14.BlockMoves
import Mathlib.Tactic.FinCases

/-!
# A pair in the full support case

Subtracting row zero from the second digits of rows one and two gives two
even vectors. Their binary dot product is zero by adding the three third-digit
inner products. In length four one of the two vectors or their difference is
constant. A single phase thus aligns a pair modulo δ².
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14.Four

variable {r : Residues}

private def diff (r : Residues) (i j l : S) := (r i l).b + (r j l).b

private theorem diff_even (h : Conditions r) (full : ∀ i j, (r i j).a = 1) (i j : S) :
    ∑ l, diff r i j l = 0 := by
  have g := (h.rows i j).2.1
  simpa only [full,one_mul,mul_one,add_comm,diff] using g

private theorem diff_orthogonal (h : Conditions r) (full : ∀ i j, (r i j).a = 1) :
    ∑ l, diff r 0 1 l * diff r 0 2 l = 0 := by
  have b := (h.rows 0 1).2.1
  have c := (h.rows 0 1).2.2
  have d := (h.rows 0 2).2.2
  have e := (h.rows 1 2).2.2
  simp only [full,one_mul,mul_one] at b c d e
  have point (x y z u v w : F) :
      (x+y)*(x+z) = (v+x*y+(x+u)) + (w+x*z+(x+u)) + (w+y*z+(y+v)) + (y+x) := by
    have := bit_idem x
    grind
  simp only [diff]
  simp_rw [fun l => point (r 0 l).b (r 1 l).b (r 2 l).b (r 0 l).c (r 1 l).c (r 2 l).c]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, c, d, e, b]
  simp

private theorem even_pair :
    ∀ a b c d e f g h : F, a+b+c+d = 0 → e+f+g+h = 0 → a*e+b*f+c*g+d*h = 0 →
      (b = a ∧ c = a ∧ d = a) ∨ (f = e ∧ g = e ∧ h = e) ∨
        (b+f = a+e ∧ c+g = a+e ∧ d+h = a+e) := by decide

private theorem uniform (h : Conditions r) (full : ∀ i j, (r i j).a = 1) :
    ∃ i j, i ≠ j ∧ ∀ l, diff r i j l = diff r i j 0 := by
  have x := diff_even h full 0 1
  have y := diff_even h full 0 2
  have z := diff_orthogonal h full
  rw [Fin.sum_univ_four] at x y z
  rcases even_pair _ _ _ _ _ _ _ _ x y z with h|h|h
  · refine ⟨0,1,by decide,fun l => ?_⟩
    fin_cases l <;> first | rfl | exact h.1 | exact h.2.1 | exact h.2.2
  · refine ⟨0,2,by decide,fun l => ?_⟩
    fin_cases l <;> first | rfl | exact h.1 | exact h.2.1 | exact h.2.2
  · refine ⟨1,2,by decide,fun l => ?_⟩
    have w (l : S) : diff r 1 2 l = diff r 0 1 l + diff r 0 2 l := by unfold diff; grind
    rw [w,w]
    fin_cases l <;> first | rfl | exact h.1 | exact h.2.1 | exact h.2.2

/-- A phase and a Hadamard strictly decrease the full support case. -/
theorem all_ones_move (h : Conditions r) (e : low r = Shape.full.grid) : CanMove r := by
  have full (i j : S) : (r i j).a = 1 := (congrFun (congrFun e i) j).trans
    ((show ∀ i j, Shape.full.grid i j = 1 by decide) i j)
  obtain ⟨i,j,hne,hd⟩ := uniform h full
  apply full_move i j (diff r i j 0) hne _ (full i)
  intro l
  rw [full,full,← hd l]
  unfold diff
  grind

/-- One certified decrease for any nonzero four-slot residue. -/
theorem decrease (h : Conditions r) (ne : ¬ ∀ i j, (r i j).a = 0) :
    CanMove r ∨ CanMove (Function.swap r) := by
  obtain ⟨s,p,q,e⟩ := classify h.even h.transpose.even ne
  have he : low (fun i j => r (p i) (q j)) = s.grid := funext fun i => funext (e i)
  by_cases ht : s = .tall
  · subst s
    right
    apply unpermute q p
    apply block_move (h.transpose.permute q p) .wide _ (by decide) (by decide)
    funext i j
    exact (e j i).trans ((show ∀ i j, Shape.tall.grid j i = Shape.wide.grid i j by decide) i j)
  left
  apply unpermute p q
  by_cases hf : s = .full
  · exact all_ones_move (h.permute p q) (hf ▸ he)
  · exact block_move (h.permute p q) s he ht hf

end QatlibQuantumCircuits.ExactCT14.Four
