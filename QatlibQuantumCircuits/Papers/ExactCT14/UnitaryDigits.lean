module

public import QatlibQuantumCircuits.Papers.ExactCT14.Denominators
public import QatlibQuantumCircuits.Papers.ExactCT14.ResidueArithmetic
import Mathlib.Tactic.LinearCombination

/-!
# Scaled orthogonality in three digits

The exact conjugate inner product controls all digits needed by the reduction.
The parity assertions only need k ≥ 1. Vanishing through the third digit needs
k ≥ 2 on the diagonal and no lower bound on k off the diagonal.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} {k : ℕ} {U : Matrix ι ι ℂ}

/-- Numerator residue of an entire matrix. -/
def digits (k : ℕ) (U : Matrix ι ι ℂ) (i j : ι) := res (δ^k * U i j)

theorem res_sum {f : ι → ℂ} (s : Finset ι) (hf : ∀ i, f i ∈ cyclo) :
    res (∑ i ∈ s, f i) = ⟨∑ i ∈ s, (res (f i)).a, ∑ i ∈ s, (res (f i)).b,
      ∑ i ∈ s, (res (f i)).c⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, res_add (hf _) (cyclo.sum_mem (fun j _ => hf j)), ih]
    simp only [Finset.sum_insert hi, Digits.add]

/-- A completely even residue can be divided through by δ, including at k = 1. -/
theorem lower_all (h : HasExp (k+1) U) (h0 : ∀ i j, (digits (k+1) U i j).a = 0) :
    HasExp k U := by
  intro i j
  obtain ⟨v,hv,e⟩ := (res_divisible (h i j)).mp (h0 i j)
  rw [sub_zero, pow_succ', mul_assoc, pow_one] at e
  rwa [mul_left_cancel₀ delta_ne e]

variable [Fintype ι] [DecidableEq ι]

/-- Orthogonality after clearing a common denominator. -/
theorem scaled_rows (hu : U ∈ unitaryGroup ι ℂ) (k : ℕ) (i j : ι) :
    ∑ l, conj (δ^k * U i l) * (δ^k * U j l) =
      if j=i then (conj δ * δ)^k else 0 := by
  have e := congrFun (congrFun (mem_unitaryGroup_iff.mp hu) j) i
  rw [star_eq_conjTranspose, mul_apply, one_apply] at e
  simp only [conjTranspose_apply, Complex.star_def] at e
  calc
    _ = (conj δ * δ)^k * ∑ l, U j l * conj (U i l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul, map_pow, mul_pow]; ring
    _ = _ := by rw [e, mul_ite, mul_one, mul_zero]

/-- The residue dot product, expanded once for use at each precision. -/
theorem digit_inner (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp k U) (i j : ι) :
    let v := fun l => (digits k U i l).adj.mul (digits k U j l)
    Digits.mk (∑ l, (v l).a) (∑ l, (v l).b) (∑ l, (v l).c) =
      res (if j=i then (conj δ * δ)^k else 0) := by
  have g := res_sum (f := fun l => conj (δ^k * U i l) * (δ^k * U j l)) Finset.univ
    (fun l => cyclo.mul_mem (conj_mem (h i l)) (h j l))
  rw [scaled_rows hu] at g
  have e (l : ι) : res (conj (δ^k * U i l) * (δ^k * U j l)) =
      (digits k U i l).adj.mul (digits k U j l) := by
    rw [res_mul (conj_mem (h i l)) (h j l), res_conj (h i l)]
    rfl
  simp only [e] at g
  exact g.symm

/-- Lemma 2, strengthened to include the diagonal at positive exponent. -/
theorem overlap_even (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp k U) (hk : 0 < k) (i j : ι) :
    ∑ l, (digits k U i l).a * (digits k U j l).a = 0 := by
  have e := congrArg Digits.a (digit_inner hu h i j)
  split_ifs at e
  · have hd := cyclo.mul_mem (conj_mem delta_mem) delta_mem
    apply e.trans
    apply (res_divisible (cyclo.pow_mem hd _)).mpr
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨_, cyclo.mul_mem (cyclo.pow_mem hd m) (conj_mem delta_mem), by rw [pow_succ]; ring⟩
  · exact e.trans (by rw [res_zero])

theorem bit_idem : ∀ a : F, a * a = a := by decide

/-- Lemma 1 for rows and columns. Both sums are in the binary field. -/
theorem weights_even (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp k U) (hk : 0 < k) (i : ι) :
    (∑ j, (digits k U i j).a) = 0 ∧ (∑ j, (digits k U j i).a) = 0 := by
  have row := overlap_even hu h hk i i
  have col := overlap_even (transpose_mem_unitaryGroup_iff.mpr hu) h.transpose hk i i
  simp only [bit_idem] at row col
  exact ⟨row,col⟩

private theorem norm_zero (k : ℕ) (hk : 2 ≤ k) : res ((conj δ * δ)^k) = ⟨0,0,0⟩ := by
  have hd := cyclo.mul_mem (conj_mem delta_mem) delta_mem
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : res ((conj δ * δ)^2) = ⟨0,0,0⟩ := by
    rw [pow_two, res_mul hd hd, res_mul (conj_mem delta_mem) delta_mem, res_conj_delta, res_delta]
    rfl
  rw [pow_add, res_mul (cyclo.pow_mem hd _) (cyclo.pow_mem hd _), h2]
  simp [Digits.mul]

/-- The three coefficient equations of a zero Gram matrix modulo δ³. -/
def Orthogonal (r : ι → ι → Digits) : Prop :=
  ∀ i j, (∑ l, (r i l).a * (r j l).a) = 0 ∧
    (∑ l, ((r i l).a * (r j l).b + (r i l).b * (r j l).a)) = 0 ∧
    (∑ l, ((r i l).a * (r j l).c + (r i l).b * (r j l).b +
      ((r i l).b + (r i l).c) * (r j l).a)) = 0

/-- The row Gram condition at every exponent at least two. -/
theorem orthogonal_digits (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp k U) (hk : 2 ≤ k) :
    Orthogonal (digits k U) := by
  intro i j
  have e := digit_inner hu h i j
  have z : res (if j=i then (conj δ * δ)^k else 0) = ⟨0,0,0⟩ := by
    split
    · exact norm_zero _ hk
    · exact res_zero
  rw [z] at e
  exact ⟨congrArg Digits.a e, congrArg Digits.b e, congrArg Digits.c e⟩

end QatlibQuantumCircuits.ExactCT14
