module

public import QatlibQuantumCircuits.Papers.ExactCT14.Elementary

/-!
# Products and genuine inverse words

Products use matrix order, acting on the rightmost factor first. Inverting a T
phase costs seven positive T phases in the elementary alphabet. The synthesis
bound counts these letters explicitly.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Product of an elementary list. -/
def product (w : List (Elem ι)) : Matrix ι ι ℂ := (w.map Elem.mat).prod

@[simp] theorem product_nil : product ([] : List (Elem ι)) = 1 := rfl

@[simp] theorem product_cons (g : Elem ι) (w : List (Elem ι)) :
    product (g::w) = g.mat * product w := rfl

@[simp] theorem product_append (w v : List (Elem ι)) :
    product (w ++ v) = product w * product v := by simp [product]

theorem product_unitary (w : List (Elem ι)) : product w ∈ unitaryGroup ι ℂ := by
  induction w with
  | nil => exact (unitaryGroup ι ℂ).one_mem
  | cons g w ih => exact (unitaryGroup ι ℂ).mul_mem g.unitary ih

/-- Symmetry of the letters makes transposition a reversal, without inversions. -/
theorem product_reverse (w : List (Elem ι)) : product w.reverse = (product w)ᵀ := by
  induction w with
  | nil => simp
  | cons g w ih => simp [ih, transpose_mul, g.symmetric]

/-- Exact action of a sequence of single-level phases. -/
theorem phase_times (i : ι) (n : ℕ) (U : Matrix ι ι ℂ) (x l : ι) :
    (product (List.replicate n (Elem.phase i)) * U) x l =
      if x=i then ζ^n * U i l else U x l := by
  induction n generalizing x with
  | zero => by_cases hx : x = i <;> simp [hx]
  | succ n ih =>
    rw [List.replicate_succ, product_cons, Matrix.mul_assoc, Elem.mat_mul]
    by_cases hx : x=i
    · subst x
      simp [Elem.act,ih,pow_succ',mul_assoc]
    · simp [Elem.act,hx,ih]

/-- A full turn leaves every row unchanged. -/
theorem phase_period (i : ι) : product (List.replicate 8 (Elem.phase i)) = 1 := by
  ext x y
  have h := phase_times i 8 1 x y
  rw [mul_one,phase_eight,one_mul] at h
  rw [h]
  split
  next he => rw [he]
  next => rfl

/-- Each primitive has a two-sided inverse of length at most seven. -/
theorem inverse_letter (g : Elem ι) : ∃ v : List (Elem ι), v.length ≤ 7 ∧
    product v * g.mat = 1 ∧ g.mat * product v = 1 := by
  cases g with
  | phase i =>
    refine ⟨List.replicate 7 (.phase i), by simp, ?_, ?_⟩
    · have e : List.replicate 8 (Elem.phase i) = List.replicate 7 (.phase i) ++ [.phase i] := by
        rfl
      simpa only [e,product_append,product_cons,product_nil,mul_one] using phase_period i
    · exact phase_period i
  | swap i j h =>
    exact ⟨[.swap i j h],by simp, by simp [Elem.swap_sq], by simp [Elem.swap_sq]⟩
  | had i j h =>
    exact ⟨[.had i j h],by simp, by simp [Elem.had_sq], by simp [Elem.had_sq]⟩

/-- Inverting a reduction trace pays for every elementary phase. -/
theorem inverse_word (w : List (Elem ι)) : ∃ v : List (Elem ι),
    v.length ≤ 7*w.length ∧ product v * product w = 1 ∧ product w * product v = 1 := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons g w ih =>
    obtain ⟨u,lu,eu,fu⟩ := inverse_letter g
    obtain ⟨v,lv,ev,fv⟩ := ih
    refine ⟨v ++ u, by simp only [List.length_append,List.length_cons]; omega, ?_, ?_⟩
    · rw [product_append,product_cons,Matrix.mul_assoc,← Matrix.mul_assoc (product u),eu,one_mul,ev]
    · rw [product_append,product_cons,Matrix.mul_assoc,← Matrix.mul_assoc (product w),fv,one_mul,fu]

end QatlibQuantumCircuits.ExactCT14
