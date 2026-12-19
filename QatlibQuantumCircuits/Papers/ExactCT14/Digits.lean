module

public import QatlibQuantumCircuits.Papers.ExactCT14.Congruence
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Three binary digits of a cyclotomic integer

At precision three, two has vanished. A representative a + δ b + δ² c is unique
for binary a,b,c. In particular one can recover each digit without choosing complex
coordinates for matrix entries.
-/

@[expose] public section

noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

/-- Binary residue field. -/
abbrev F := ZMod 2

/-- Lift a digit to zero or one in the ambient scalars. -/
def bit (a : F) : ℂ := if a = 0 then 0 else 1

/-- Dichotomy in the residue field. -/
theorem cases_bit : ∀ a : F, a = 0 ∨ a = 1 := by decide

@[simp] theorem bit_zero : bit 0 = 0 := ite_eq_left rfl
@[simp] theorem bit_one : bit 1 = 1 := ite_eq_right one_ne_zero

theorem bit_mem (a : F) : bit a ∈ cyclo := by
  rcases cases_bit a with rfl | rfl
  · exact cyclo.zero_mem
  · rw [bit_one]; exact cyclo.one_mem

/-- Lifted products are exact. -/
theorem bit_mul (a b : F) : bit (a*b) = bit a * bit b := by
  rcases cases_bit a with rfl | rfl <;> simp

/-- Lifted sums agree at precision three. -/
theorem bit_add (a b : F) : Cong 3 (bit a + bit b) (bit (a+b)) := by
  rcases cases_bit a with rfl | rfl <;> rcases cases_bit b with rfl | rfl <;>
    simp only [zero_add, add_zero, bit_zero, bit_one, show (1:F)+1=0 by decide] <;>
      try exact Cong.refl _ _
  rw [one_add_one_eq_two]
  exact two_cong.weaken (by decide)

/-- Every cyclotomic integer can be divided by δ with a binary remainder. -/
theorem split_digit {x : ℂ} (hx : x ∈ cyclo) :
    ∃ a : F, ∃ y ∈ cyclo, x = bit a + δ*y := by
  obtain ⟨a,b,c,d,rfl⟩ := coords hx
  by_cases h : (a+b+c+d) % 2 = 0
  · obtain ⟨y, hy, e⟩ := even_divides h
    exact ⟨0,y,hy,by simpa using e⟩
  · obtain ⟨y, hy, e⟩ := even_divides (a:=a-1) (b:=b) (c:=c) (d:=d) (by omega)
    refine ⟨1,y,hy,?_⟩
    rw [bit_one]
    unfold coord at *
    push_cast at e
    linear_combination e

private theorem same_bit {a b : F} (h : Cong 1 (bit a) (bit b)) : a = b := by
  rcases cases_bit a with rfl | rfl <;> rcases cases_bit b with rfl | rfl <;>
    simp only [bit_zero, bit_one] at h <;> try rfl
  · exact (one_not_cong h.symm).elim
  · exact (one_not_cong h).elim

/-- A common prefix can be read off and cancelled. -/
theorem prefix_eq {k : ℕ} {x y : ℂ} {a b : F} (hx : x ∈ cyclo) (hy : y ∈ cyclo)
    (h : Cong (k+1) (bit a + δ*x) (bit b + δ*y)) : a = b ∧ Cong k x y := by
  have hx' : Cong 1 (bit a + δ*x) (bit a) := ⟨x,hx,by ring⟩
  have hy' : Cong 1 (bit b + δ*y) (bit b) := ⟨y,hy,by ring⟩
  have hab := same_bit (hx'.symm.trans ((h.weaken (by omega)).trans hy'))
  subst b
  refine ⟨rfl, Cong.cancel ?_⟩
  obtain ⟨v,hv,e⟩ := h
  exact ⟨v,hv,by linear_combination e⟩

/-- Digits in ascending powers of δ. -/
structure Digits where
  a : F
  b : F
  c : F
  deriving DecidableEq

namespace Digits

/-- A convenient representative of the class. -/
def val (r : Digits) := bit r.a + δ * (bit r.b + δ * bit r.c)

theorem mem (r : Digits) : r.val ∈ cyclo :=
  cyclo.add_mem (bit_mem _) (cyclo.mul_mem delta_mem
    (cyclo.add_mem (bit_mem _) (cyclo.mul_mem delta_mem (bit_mem _))))

/-- Three digits suffice and can be chosen independently for every entry. -/
theorem exists_digits {x : ℂ} (h : x ∈ cyclo) : ∃ r : Digits, Cong 3 x r.val := by
  obtain ⟨a,y,hy,e⟩ := split_digit h
  obtain ⟨b,z,hz,f⟩ := split_digit hy
  obtain ⟨c,u,hu,g⟩ := split_digit hz
  refine ⟨⟨a,b,c⟩,u,hu,?_⟩
  rw [e, f, g]
  simp only [val]
  ring

/-- Uniqueness of three binary digits. -/
theorem unique {r s : Digits} (h : Cong 3 r.val s.val) : r = s := by
  obtain ⟨a,b,c⟩ := r
  obtain ⟨d,e,f⟩ := s
  simp only [val] at h
  obtain ⟨rfl,h'⟩ := prefix_eq
    (cyclo.add_mem (bit_mem b) (cyclo.mul_mem delta_mem (bit_mem c)))
    (cyclo.add_mem (bit_mem e) (cyclo.mul_mem delta_mem (bit_mem f))) h
  obtain ⟨rfl,h''⟩ := prefix_eq (bit_mem c) (bit_mem f) h'
  rw [same_bit h'']

end Digits

/-- Residues are read only on integral inputs. -/
def res (x : ℂ) : Digits := by
  classical
  exact if h : x ∈ cyclo then (Digits.exists_digits h).choose else ⟨0,0,0⟩

/-- The chosen representative differs by a multiple of δ³. -/
theorem res_spec {x : ℂ} (h : x ∈ cyclo) : Cong 3 x (res x).val := by
  rw [res, dite_eq_left h]
  exact (Digits.exists_digits h).choose_spec

/-- Read a known representative. -/
theorem read_digits {x : ℂ} {r : Digits} (h : Cong 3 x r.val) : res x = r :=
  Digits.unique ((res_spec (h.mem r.mem)).symm.trans h)

/-- At precision three, equality of digits is equivalent to congruence. -/
theorem res_eq {x y : ℂ} (hx : x ∈ cyclo) (hy : y ∈ cyclo) :
    res x = res y ↔ Cong 3 x y := by
  constructor
  · intro he
    have h := res_spec hx
    rw [he] at h
    exact h.trans (res_spec hy).symm
  · exact fun h => read_digits (h.trans (res_spec hy))

@[simp] theorem res_zero : res 0 = ⟨0,0,0⟩ := by
  apply read_digits
  simp only [Digits.val, bit_zero, mul_zero, add_zero]
  exact Cong.refl _ _

@[simp] theorem res_one : res 1 = ⟨1,0,0⟩ := by
  apply read_digits
  simp only [Digits.val, bit_one, bit_zero, mul_zero, add_zero]
  exact Cong.refl _ _

end QatlibQuantumCircuits.ExactCT14
