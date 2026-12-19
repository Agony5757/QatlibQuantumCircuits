module

public import QatlibQuantumCircuits.Papers.ExactCT14.IntegerSpan
import Mathlib.Tactic.LinearCombination

/-!
# Congruences in the cyclotomic integer lattice

A difference is represented by its integral quotient. Cancellation and the two
Hadamard outputs can therefore be expressed over ℂ without quotient coercions.
-/

@[expose] public section

noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open scoped ComplexConjugate

/-- Congruence modulo the indicated power of δ. -/
def Cong (k : ℕ) (x y : ℂ) : Prop := ∃ z ∈ cyclo, x - y = δ ^ k * z

variable {k m : ℕ} {x y z w : ℂ}

/-- Reflexivity. -/
@[refl] theorem Cong.refl (k : ℕ) (x : ℂ) : Cong k x x :=
  ⟨0, cyclo.zero_mem, by simp⟩

/-- Reverse the difference. -/
@[symm] theorem Cong.symm (h : Cong k x y) : Cong k y x := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨-v, cyclo.neg_mem hv, by linear_combination -e⟩

/-- Add two consecutive differences. -/
theorem Cong.trans (h : Cong k x y) (g : Cong k y z) : Cong k x z := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, f⟩ := g
  exact ⟨u + v, cyclo.add_mem hu hv, by linear_combination e + f⟩

/-- Lower the precision of a congruence. -/
theorem Cong.weaken (h : Cong k x y) (hm : m ≤ k) : Cong m x y := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨δ ^ (k-m)*u, cyclo.mul_mem (cyclo.pow_mem delta_mem _) hu,
    by rw [e, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]⟩

/-- Recover integrality from a known representative. -/
theorem Cong.mem (h : Cong k x y) (hy : y ∈ cyclo) : x ∈ cyclo := by
  obtain ⟨u, hu, e⟩ := h
  rw [sub_eq_iff_eq_add.mp e]
  exact cyclo.add_mem (cyclo.mul_mem (cyclo.pow_mem delta_mem _) hu) hy

/-- Add equal-precision congruences. -/
theorem Cong.add (h : Cong k x y) (g : Cong k z w) : Cong k (x+z) (y+w) := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, f⟩ := g
  exact ⟨u + v, cyclo.add_mem hu hv, by linear_combination e + f⟩

/-- Multiply by an integral scalar. -/
theorem Cong.left (h : Cong k x y) (hz : z ∈ cyclo) : Cong k (z*x) (z*y) := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨z*u, cyclo.mul_mem hz hu, by linear_combination z * e⟩

/-- Multiplicativity, with integrality on the two outside factors. -/
theorem Cong.mul (h : Cong k x y) (g : Cong k z w) (hx : x ∈ cyclo) (hw : w ∈ cyclo) :
    Cong k (x*z) (y*w) := by
  apply (g.left hx).trans
  simpa only [mul_comm w] using h.left hw

/-- Conjugating δ multiplies it by the inverse phase. -/
theorem conj_delta : conj δ = δ * conj ζ := by
  unfold δ
  rw [map_add, map_one, add_mul, mul_comm ζ, phase_norm]
  ring

/-- Complex conjugation descends to the residue rings. -/
theorem Cong.conjugate (h : Cong k x y) : Cong k (conj x) (conj y) := by
  obtain ⟨v, hv, f⟩ := h
  refine ⟨conj ζ ^ k * conj v,
    cyclo.mul_mem (cyclo.pow_mem (conj_mem phase_mem) _) (conj_mem hv), ?_⟩
  rw [← map_sub, f, map_mul, map_pow, conj_delta, mul_pow, mul_assoc]

/-- Prefixing a digit by zero increases the precision by one place. -/
theorem Cong.lift (h : Cong k x y) : Cong (k+1) (δ*x) (δ*y) := by
  obtain ⟨v, hv, f⟩ := h
  exact ⟨v, hv, by rw [← mul_sub, f, pow_succ']; ring⟩

/-- Cancel the first, common, digit. -/
theorem Cong.cancel (h : Cong (k+1) (δ*x) (δ*y)) : Cong k x y := by
  obtain ⟨v, hv, f⟩ := h
  exact ⟨v, hv, mul_left_cancel₀ delta_ne (by rw [mul_sub, f, pow_succ', mul_assoc])⟩

/-- Two vanishes at precision four. -/
theorem two_cong : Cong 4 2 0 := by
  simpa only [Cong, sub_zero] using two_delta

/-- At precision at most four, sums and differences have the same residue. -/
theorem plus_minus (hk : k ≤ 4) (x : ℂ) (hy : y ∈ cyclo) : Cong k (x+y) (x-y) := by
  obtain ⟨u, hu, e⟩ := (two_cong.weaken hk).left hy
  exact ⟨u, hu, by linear_combination e⟩

/-- One cannot have δ as an integral factor. The constant norm coordinate
of a multiple would be even. -/
theorem one_not_cong : ¬ Cong 1 1 0 := by
  rintro ⟨v, hv, h⟩
  obtain ⟨a,b,c,d,rfl⟩ := coords hv
  rw [sub_zero, pow_one] at h
  have H : conj (δ * coord a b c d) * (δ * coord a b c d) = 1 := by rw [← h]; simp
  rw [map_mul, mul_mul_mul_comm, delta_norm, coord_norm] at H
  let p := a^2 + b^2 + c^2 + d^2
  let q := a*b + b*c + c*d - d*a
  have he : ((2*p + 2*q : ℤ) : ℂ) + ((p + 2*q : ℤ) : ℂ) * rTwo =
      ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * rTwo := by
    change (2 + rTwo) * ((p : ℂ) + (q : ℂ) * rTwo) = 1 at H
    push_cast
    linear_combination H - (q : ℂ) * rTwo_sq
  have hbad := (quadratic_eq he).1
  omega

/-- An even coordinate sum supplies the integral quotient by δ. -/
theorem even_divides {a b c d : ℤ} (h : (a+b+c+d) % 2 = 0) :
    Cong 1 (coord a b c d) 0 := by
  let u := (a+b-c+d) / 2
  have he : 2 * u = a+b-c+d := by unfold u; omega
  have hc : 2 * (u : ℂ) = a+b-c+d := by exact_mod_cast he
  refine ⟨_, coord_mem u (b-u) (c-b+u) (u-a), ?_⟩
  unfold coord δ
  push_cast
  linear_combination -(u - (a : ℂ)) * phase_four - ζ^3 * hc

end QatlibQuantumCircuits.ExactCT14
