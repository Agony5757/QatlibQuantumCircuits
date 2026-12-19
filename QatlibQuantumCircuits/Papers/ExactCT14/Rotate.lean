module

public import QatlibQuantumCircuits.Papers.ExactCT14.Words
public import QatlibQuantumCircuits.Papers.ExactCT14.MatchedPair
public import QatlibQuantumCircuits.Papers.ExactCT14.PhaseClasses
public import QatlibQuantumCircuits.Papers.ExactCT14.UnitaryDigits
import Mathlib.Tactic.LinearCombination

/-!
# Realizing a digit correction with elementary matrices

The same one-level phase is used in every column. The following normalized
Hadamard is an honest two-level matrix. The new leading bits are computed even
when the denominator exponent of the whole matrix stays unchanged.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

/-- Correct the second and third digits of the first input and mix the pair. -/
def rotate {ι : Type*} (i j : ι) (h : i ≠ j) (b c : F) : List (Elem ι) :=
  .had i j h :: List.replicate (expBits b c) (.phase i)

theorem rotate_length {ι : Type*} (i j : ι) (h : i ≠ j) (b c : F) :
    (rotate i j h b c).length ≤ 4 := by
  simp only [rotate,List.length_cons,List.length_replicate]
  have := expBits_lt b c
  omega

/-- The two bits of a phase correction give a truncated polynomial product. -/
private theorem corrected {x y : ℂ} (hx : x ∈ cyclo) (hy : y ∈ cyclo) (b c : F)
    (e : (res x).a = (res y).a) (f : (res x).b + b*(res x).a = (res y).b) :
    let u := ζ ^ expBits b c * x
    let z := (res x).c + b*(res x).b + c*(res x).a + (res y).c
    (u+y)/rTwo ∈ cyclo ∧ (u-y)/rTwo ∈ cyclo ∧
    (res ((u+y)/rTwo)).a = z ∧ (res ((u-y)/rTwo)).a = z := by
  have h' := cyclo.pow_mem phase_mem (expBits b c)
  have hr := (res_mul h' hx).trans (congrArg (fun r => Digits.mul r (res x)) (res_expBits b c))
  have ha : (res (ζ ^ expBits b c * x)).a = (res y).a := by rw [hr]; simpa [Digits.mul] using e
  have hb : (res (ζ ^ expBits b c * x)).b = (res y).b := by rw [hr]; simpa [Digits.mul] using f
  have hc : (res (ζ ^ expBits b c * x)).c = (res x).c + b*(res x).b + c*(res x).a := by
    rw [hr]
    simp [Digits.mul]
  have h := matched_digits (cyclo.mul_mem h' hx) hy ha hb
  rw [hc] at h
  exact h

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {k : ℕ} {U : Matrix ι ι ℂ}

/-- The action written in the coordinates of the input matrix. -/
theorem rotate_mul (i j : ι) (h : i ≠ j) (b c : F) (U : Matrix ι ι ℂ) (x l : ι) :
    (product (rotate i j h b c) * U) x l =
      if x=i then (ζ^expBits b c * U i l + U j l) / rTwo
      else if x=j then (ζ^expBits b c * U i l - U j l) / rTwo else U x l := by
  rw [rotate, product_cons, Matrix.mul_assoc, Elem.mat_mul]
  simp only [Elem.act,phase_times,ite_true,ite_eq_right (Ne.symm h)]
  split_ifs <;> rfl

/-- Output on one arbitrary row and column at the input exponent. -/
theorem rotate_entry (hu : HasExp k U) (i j : ι) (h : i ≠ j) (b c : F) (x l : ι)
    (e : (digits k U i l).a = (digits k U j l).a)
    (f : (digits k U i l).b + b*(digits k U i l).a = (digits k U j l).b) :
    let V := product (rotate i j h b c) * U
    δ^k * V x l ∈ cyclo ∧ (digits k V x l).a =
      if x=i ∨ x=j then (digits k U i l).c + b*(digits k U i l).b +
        c*(digits k U i l).a + (digits k U j l).c else (digits k U x l).a := by
  have h' := corrected (hu i l) (hu j l) b c e f
  dsimp only at h' ⊢
  unfold digits
  rw [rotate_mul]
  obtain ⟨hp,hm,ep,em⟩ := h'
  by_cases hi : x=i
  · subst x
    simp only [true_or, ite_true]
    rw [← mul_div_assoc, mul_add, mul_left_comm (δ^k) (ζ^expBits b c)]
    exact ⟨hp,ep⟩
  by_cases hj : x=j
  · subst x
    simp only [ite_eq_right hi, or_true, ite_true]
    rw [← mul_div_assoc, mul_sub, mul_left_comm (δ^k) (ζ^expBits b c)]
    exact ⟨hm,em⟩
  simp only [hi,hj, ite_false,false_or]
  exact ⟨hu x l,trivial⟩

end QatlibQuantumCircuits.ExactCT14
