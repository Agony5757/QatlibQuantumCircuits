module

public import QatlibQuantumCircuits.Papers.ExactCT14.Words
public import QatlibQuantumCircuits.Papers.ExactCT14.SmallNorm
public import QatlibQuantumCircuits.Papers.ExactCT14.Digits
import Mathlib.Tactic.LinearCombination

/-!
# Checks on the printed formulas and counting convention

The sign of conjugation, the difference between a binary expansion and a
binary vector space, and the alphabet cost of a single inverse phase are
independent of the positive synthesis theorem.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Complex Matrix
open scoped ComplexConjugate

/-- Definition 2 at its middle coefficient. Ordinary conjugation sends i to
−i, whereas the other embedding fixes it. -/
theorem conjugation_sign :
    conj (coord 0 0 1 0) = -I ∧ conj (coord 0 0 1 0) ≠ coord 0 0 1 0 ∧
    (Coeff.other ⟨0,0,1,0⟩).val = I := by
  have hn : -I ≠ I := by
    intro e
    have := congrArg Complex.im e
    norm_num at this
  simp [coord, phase_sq, Coeff.val, Coeff.other, hn]

/-- Remark 6 at precision five. Addition is no longer coefficientwise binary
addition, since the class of one does not have additive order two. -/
theorem carry_at_five : Cong 4 (1+1) 0 ∧ ¬ Cong 5 (1+1) 0 := by
  rw [one_add_one_eq_two]
  refine ⟨two_cong,?_⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨u,hu,e⟩ := delta_associates.1
  have h4 : δ^4 = 2*u^2 := by rw [show 4=2*2 from rfl,pow_mul,e,mul_pow,rTwo_sq]
  apply one_not_cong
  refine ⟨_,cyclo.mul_mem (cyclo.pow_mem hu 2) hv,?_⟩
  rw [sub_zero,pow_one]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [sub_zero, show 5=4+1 from rfl, pow_succ, h4] at h
  linear_combination h

/-- A single binary expansion, with least significant digit first. -/
def expand : List F → ℂ
  | [] => 0
  | a::l => bit a + δ*expand l

private theorem expand_mem (w : List F) : expand w ∈ cyclo := by
  induction w with
  | nil => exact cyclo.zero_mem
  | cons a w ih => exact cyclo.add_mem (bit_mem _) (cyclo.mul_mem delta_mem ih)

/-- A digit representation exists at all precisions, including beyond the
range of coefficientwise binary addition. -/
theorem expansion_exists (n : ℕ) {x : ℂ} (h : x ∈ cyclo) :
    ∃ w : List F, w.length = n ∧ Cong n x (expand w) := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,x,h,by simp [expand]⟩
  | succ n ih =>
    obtain ⟨a,y,hy,e⟩ := split_digit h
    obtain ⟨w,hw,he⟩ := ih hy
    exact ⟨a::w, by simp [hw], e.symm ▸ (Cong.refl (n+1) (bit a)).add he.lift⟩

/-- The all-precision statement is uniqueness of digits. -/
theorem expansion_unique (v w : List F) (len : v.length = w.length)
    (h : Cong v.length (expand v) (expand w)) : v = w := by
  induction v generalizing w with
  | nil => simpa using len.symm
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have e := prefix_eq (k:=v.length) (a:=a) (b:=b) (expand_mem v) (expand_mem w) h
      rw [e.1,ih w (by simpa using len) e.2]

/-- A positive one-level phase does not have a one-letter inverse in dimension
one. In particular that inverse cannot simply be counted as another letter of
Definition 8. -/
theorem inverse_phase_cost :
    ¬ ∃ w : List (Elem Unit), w.length ≤ 1 ∧ product w * (Elem.phase ()).mat = 1 := by
  rintro ⟨w,hlen,he⟩
  have e := congrFun (congrFun he ()) ()
  have u := phase_four
  cases w with
  | nil =>
    have f : ζ = 1 := by simpa [Elem.mat,Elem.act] using e
    rw [f] at u
    norm_num at u
  | cons g w =>
    have hw : w = [] := by simpa using hlen
    subst w
    cases g with
    | swap _ _ h | had _ _ h => exact h (Subsingleton.elim _ _)
    | phase i =>
      cases i
      simp only [product_cons,product_nil,mul_one,Elem.mat_mul] at e
      have f : ζ * ζ = 1 := by simpa [Elem.mat,Elem.act] using e
      rw [show 4 = 2*2 from rfl,pow_mul,pow_two ζ,f] at u
      norm_num at u

end QatlibQuantumCircuits.ExactCT14
