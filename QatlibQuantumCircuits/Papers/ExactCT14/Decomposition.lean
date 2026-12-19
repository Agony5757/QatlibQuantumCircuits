module

public import QatlibQuantumCircuits.Papers.ExactCT14.LowerStep
public import QatlibQuantumCircuits.Papers.ExactCT14.BaseReduction

/-!
# An explicit linear elementary synthesis bound

We prove Lemma 9 at cost twenty. Applying the entire reduction to the adjoint
and reading the two sides in cyclic order gives the original operator. This
keeps the very same constants for the positive-phase alphabet of Theorem 1.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Matrix
open scoped ComplexConjugate

variable {ι : Type*} {U : Matrix ι ι ℂ} {k : ℕ}

/-- Conjugation of the denominator only changes its integral unit factor. -/
theorem HasExp.adjoint (h : HasExp k U) : HasExp k Uᴴ := by
  intro i j
  have e : ζ * conj δ = δ := by rw [conj_delta,mul_left_comm,mul_comm ζ,phase_norm,mul_one]
  have g := cyclo.mul_mem (cyclo.pow_mem phase_mem k) (conj_mem (h j i))
  rw [map_mul,map_pow,← mul_assoc,← mul_pow,e] at g
  exact g

variable [Fintype ι] [DecidableEq ι]

/-- A strict drop of the *least* exponent with at most twenty letters in total. -/
theorem bounded_step (d : Fintype.card ι ≤ 4) (hu : U ∈ unitaryGroup ι ℂ)
    (h : LeastExp k U) (hk : 1 < k) :
    ∃ (w v : List (Elem ι)) (j : ℕ), w.length + v.length ≤ 20 ∧ j < k ∧
      LeastExp j (product w * U * product v) := by
  obtain ⟨e⟩ := Four.slots d
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨w,v,hw,he⟩ := Four.clear_level e hu h.1 (by omega)
  obtain ⟨j,hj,hj'⟩ := he.least
  have := Four.stages_le (Four.level e (n+1) U)
  exact ⟨w,v,j,by omega,by omega,hj'⟩

/-- Clear a common exponent to identity. Nonminimal exponents are allowed. -/
theorem reduce_unitary (d : Fintype.card ι ≤ 4) (hu : U ∈ unitaryGroup ι ℂ)
    (h : HasExp k U) : ∃ w v : List (Elem ι),
    w.length + v.length ≤ 20*k + 8*Fintype.card ι ∧ product w * U * product v = 1 := by
  induction k generalizing U with
  | zero =>
    obtain ⟨w,hw,_,he⟩ := base_reduction hu h
    exact ⟨w,[],by simp [hw,he]⟩
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨w,hw,_,he⟩ := base_reduction hu (one_implies_zero hu h)
      exact ⟨w,[],by simp [he]; omega⟩
    obtain ⟨e⟩ := Four.slots d
    obtain ⟨a,b,hab,he⟩ := Four.clear_level e hu h (by omega)
    have le := Four.stages_le (Four.level e (k+1) U)
    have hu' := (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem
      (product_unitary a) hu) (product_unitary b)
    obtain ⟨w,v,hw,eq⟩ := ih hu' he
    refine ⟨w++a,b++v,?_,?_⟩
    · rw [List.length_append,List.length_append]; omega
    · simpa only [product_append,Matrix.mul_assoc] using eq

/-- Theorem 1 in every finite index type of size at most four. The actual word
contains at most 20 k + 8 d positive elementary letters. -/
theorem elementary_synthesis (d : Fintype.card ι ≤ 4) (hu : U ∈ unitaryGroup ι ℂ)
    (h : HasExp k U) : ∃ w : List (Elem ι),
    w.length ≤ 20*k + 8*Fintype.card ι ∧ product w = U := by
  have ha : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose,conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff.mp hu
  obtain ⟨w,v,hl,he⟩ := reduce_unitary d ha h.adjoint
  refine ⟨v++w, by rw [List.length_append]; omega,?_⟩
  have hw := mem_unitaryGroup_iff'.mp (product_unitary w)
  have hu' := mem_unitaryGroup_iff.mp hu
  rw [star_eq_conjTranspose] at hu'
  have h1 : Uᴴ * product v = star (product w) := by
    calc
      _ = star (product w) * (product w * Uᴴ * product v) := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hw,one_mul]
      _ = _ := by rw [he,mul_one]
  rw [product_append]
  calc
    _ = U * (Uᴴ * product v) * product w := by rw [← Matrix.mul_assoc,hu',one_mul]
    _ = U := by rw [h1,Matrix.mul_assoc,hw,mul_one]

/-- The dyadic entry hypothesis alone supplies the least exponent and the
bounded decomposition simultaneously. -/
theorem dyadic_synthesis (d : Fintype.card ι ≤ 4) (hu : U ∈ unitaryGroup ι ℂ)
    (hd : ∀ i j, Dyadic (U i j)) : ∃ (k : ℕ) (w : List (Elem ι)), LeastExp k U ∧
    w.length ≤ 20*k + 8*Fintype.card ι ∧ product w = U := by
  obtain ⟨k,hk⟩ := least_exists hd
  obtain ⟨w,hw⟩ := elementary_synthesis d hu hk.1
  exact ⟨k,w,hk,hw⟩

end QatlibQuantumCircuits.ExactCT14
