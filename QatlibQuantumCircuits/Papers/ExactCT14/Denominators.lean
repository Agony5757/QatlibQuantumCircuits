module

public import QatlibQuantumCircuits.Papers.ExactCT14.IntegerSpan
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# From dyadic coordinates to a common δ-exponent

The domain uses an ordinary power of two clearing the four rational coefficients.
The least δ-exponent exists on every finite matrix over this domain. No inverse
of δ is treated as integral.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open scoped Matrix

/-- An element of D[ω] in common-denominator form. -/
def Dyadic (x : ℂ) : Prop := ∃ n : ℕ, (2:ℂ)^n * x ∈ cyclo

/-- Equivalence to the original coefficient presentation with a common dyadic denominator. -/
theorem dyadic_iff (x : ℂ) :
    Dyadic x ↔ ∃ (n : ℕ) (a b c d : ℤ), x = coord a b c d / 2^n := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨a,b,c,d,e⟩ := coords h
    exact ⟨n,a,b,c,d,(eq_div_iff (pow_ne_zero n (by norm_num))).mpr ((mul_comm _ _).trans e)⟩
  · rintro ⟨n,a,b,c,d,rfl⟩
    refine ⟨n,?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero n (by norm_num) : (2:ℂ)^n ≠ 0)]
    exact coord_mem _ _ _ _

/-- Raising an acceptable exponent preserves integrality. -/
theorem raise_exp {x : ℂ} {k m : ℕ} (h : δ^k * x ∈ cyclo) (le : k ≤ m) :
    δ^m * x ∈ cyclo := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm, pow_add, mul_assoc]
  exact cyclo.mul_mem (cyclo.pow_mem delta_mem _) h

/-- A common power of √2 in the denominator costs at most twice its exponent. -/
theorem clear_sqrt {x : ℂ} {n : ℕ} (h : rTwo^n * x ∈ cyclo) : δ^(2*n) * x ∈ cyclo := by
  obtain ⟨v,hv,e⟩ := delta_associates.1
  rw [pow_mul,e,mul_comm rTwo,mul_pow,mul_assoc]
  exact cyclo.mul_mem (cyclo.pow_mem hv _) h

/-- Definition 5 applies to every dyadic scalar and only to those scalars. -/
theorem dyadic_delta (x : ℂ) : Dyadic x ↔ ∃ k : ℕ, δ^k * x ∈ cyclo := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨2*(2*n), clear_sqrt (by rw [pow_mul, rTwo_sq]; exact h)⟩
  · rintro ⟨k,h⟩
    obtain ⟨v,hv,e⟩ := two_delta
    refine ⟨k,?_⟩
    rw [e, mul_comm (δ^4), mul_pow, ← pow_mul, mul_assoc]
    exact cyclo.mul_mem (cyclo.pow_mem hv _) (raise_exp h (by omega))

variable {ι : Type*} {U : Matrix ι ι ℂ} {k m : ℕ}

/-- Common exponent, with no minimality assumption. -/
def HasExp (k : ℕ) (U : Matrix ι ι ℂ) : Prop := ∀ i j, δ^k * U i j ∈ cyclo

/-- Minimality in the sense of Definition 5. -/
def LeastExp (k : ℕ) (U : Matrix ι ι ℂ) : Prop := HasExp k U ∧ ∀ m, HasExp m U → k ≤ m

theorem HasExp.mono (h : HasExp k U) (hm : k ≤ m) : HasExp m U :=
  fun i j => raise_exp (h i j) hm

theorem HasExp.transpose (h : HasExp k U) : HasExp k Uᵀ := fun i j => h j i

theorem HasExp.dyadic (h : HasExp k U) (i j : ι) : Dyadic (U i j) :=
  (dyadic_delta _).mpr ⟨_,h i j⟩

/-- A common exponent bounds the least one. -/
theorem HasExp.least (h : HasExp k U) : ∃ m ≤ k, LeastExp m U := by
  classical
  have ex : ∃ m, HasExp m U := ⟨k,h⟩
  exact ⟨Nat.find ex, Nat.find_min' ex h, Nat.find_spec ex,
    fun _ g => Nat.find_min' ex g⟩

/-- On a finite input the maximum of the entry denominators suffices. -/
theorem least_exists [Fintype ι] (h : ∀ i j, Dyadic (U i j)) : ∃ k, LeastExp k U := by
  choose n hn using fun i j => (dyadic_delta _).mp (h i j)
  have he : HasExp (Finset.univ.sup fun p : ι × ι => n p.1 p.2) U := by
    intro i j
    exact raise_exp (hn i j) (Finset.le_sup (f := fun p : ι × ι => n p.1 p.2)
      (Finset.mem_univ (i,j)))
  obtain ⟨m,_,hm⟩ := he.least
  exact ⟨m,hm⟩

/-- The numerator convention of the abstract, over real integers and the imaginary unit. -/
def AbstractExp (n : ℕ) (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, ∃ a b c d : ℤ,
    U i j = (a + b*rTwo + Complex.I * (c + d*rTwo)) / rTwo^n

/-- Convert the input convention of the abstract to the one in Theorem 1. -/
theorem AbstractExp.bound (h : AbstractExp k U) : HasExp (2*k) U := by
  intro i j
  apply clear_sqrt
  obtain ⟨a,b,c,d,he⟩ := h i j
  rw [he, mul_div_cancel₀ _ (pow_ne_zero k rTwo_ne)]
  have zz (z : ℤ) : (z:ℂ) ∈ cyclo := by simp
  exact cyclo.add_mem (cyclo.add_mem (zz a) (cyclo.mul_mem (zz b) rTwo_mem))
    (cyclo.mul_mem i_mem (cyclo.add_mem (zz c) (cyclo.mul_mem (zz d) rTwo_mem)))

end QatlibQuantumCircuits.ExactCT14
