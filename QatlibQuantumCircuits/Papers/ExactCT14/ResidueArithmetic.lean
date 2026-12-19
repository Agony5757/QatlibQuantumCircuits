module

public import QatlibQuantumCircuits.Papers.ExactCT14.Digits
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic of the first three digits

We work modulo δ³ throughout. The conjugation formula is obtained by computing
the actual complex conjugate of δ in these coordinates.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open scoped ComplexConjugate

namespace Digits

/-- Coefficientwise addition. -/
def add (r s : Digits) : Digits := ⟨r.a+s.a, r.b+s.b, r.c+s.c⟩

/-- Polynomial multiplication truncated at degree two. -/
def mul (r s : Digits) : Digits :=
  ⟨r.a*s.a, r.a*s.b+r.b*s.a, r.a*s.c+r.b*s.b+r.c*s.a⟩

/-- Conjugation substitutes δ + δ² for δ. -/
def adj (r : Digits) : Digits := ⟨r.a,r.b,r.b+r.c⟩

private theorem combine {x y z : ℂ} {a b c : F}
    (ha : Cong 3 x (bit a)) (hb : Cong 3 y (bit b)) (hc : Cong 3 z (bit c)) :
    Cong 3 (x + δ*(y + δ*z)) (Digits.val ⟨a,b,c⟩) :=
  ha.add ((hb.add (hc.left delta_mem)).left delta_mem)

theorem val_add (r s : Digits) : Cong 3 (r.val + s.val) (r.add s).val := by
  convert combine (bit_add r.a s.a) (bit_add r.b s.b) (bit_add r.c s.c) using 1
  unfold val
  ring
  rfl

theorem val_mul (r s : Digits) : Cong 3 (r.val * s.val) (r.mul s).val := by
  have h := combine (Cong.refl 3 (bit (r.a*s.a))) (bit_add (r.a*s.b) (r.b*s.a))
    (((bit_add (r.a*s.c) (r.b*s.b)).add (Cong.refl 3 (bit (r.c*s.a)))).trans
      (bit_add (r.a*s.c+r.b*s.b) (r.c*s.a)))
  simp only [bit_mul] at h
  apply Cong.trans _ h
  refine ⟨bit r.b*bit s.c + bit r.c*bit s.b + δ*(bit r.c*bit s.c), ?_, ?_⟩
  · exact cyclo.add_mem (cyclo.add_mem (cyclo.mul_mem (bit_mem _) (bit_mem _))
      (cyclo.mul_mem (bit_mem _) (bit_mem _)))
        (cyclo.mul_mem delta_mem (cyclo.mul_mem (bit_mem _) (bit_mem _)))
  · unfold val; ring

end Digits

variable {x y : ℂ}

/-- Residues of sums. -/
theorem res_add (hx : x ∈ cyclo) (hy : y ∈ cyclo) :
    res (x+y) = (res x).add (res y) :=
  read_digits (((res_spec hx).add (res_spec hy)).trans (Digits.val_add _ _))

/-- Residues of products. -/
theorem res_mul (hx : x ∈ cyclo) (hy : y ∈ cyclo) :
    res (x*y) = (res x).mul (res y) :=
  read_digits (((res_spec hx).mul (res_spec hy) hx (Digits.mem _)).trans (Digits.val_mul _ _))

/-- Negation agrees with identity at this precision. -/
theorem res_neg (hx : x ∈ cyclo) : res (-x) = res x := by
  apply (res_eq (cyclo.neg_mem hx) hx).mpr
  simpa only [zero_add, zero_sub] using (plus_minus (show 3 ≤ 4 by decide) 0 hx).symm

/-- Difference and sum agree at this precision. -/
theorem res_sub (hx : x ∈ cyclo) (hy : y ∈ cyclo) :
    res (x-y) = (res x).add (res y) := by
  rw [sub_eq_add_neg, res_add hx (cyclo.neg_mem hy), res_neg hy]

@[simp] theorem res_delta : res δ = ⟨0,1,0⟩ := by
  apply read_digits
  simp only [Digits.val, bit_zero, bit_one, mul_zero, add_zero, mul_one, zero_add]
  exact Cong.refl _ _

@[simp] theorem res_phase : res ζ = ⟨1,1,0⟩ := by
  rw [show ζ = δ-1 by unfold δ; ring, res_sub delta_mem cyclo.one_mem, res_delta, res_one]
  rfl

@[simp] theorem res_bit (a : F) : res (bit a) = ⟨a,0,0⟩ := by
  rcases cases_bit a with rfl | rfl <;> simp

theorem res_conj_delta : res (conj δ) = ⟨0,1,1⟩ := by
  rw [conj_delta, res_mul delta_mem (conj_mem phase_mem), conj_phase,
    res_neg (cyclo.pow_mem phase_mem _), show ζ^3 = (ζ*ζ)*ζ by ring,
    res_mul (cyclo.mul_mem phase_mem phase_mem) phase_mem, res_mul phase_mem phase_mem,
    res_delta, res_phase]
  rfl

private theorem bit_fixed (a : F) : conj (bit a) = bit a := by
  rcases cases_bit a with rfl | rfl <;> simp

/-- Residues commute with the involution in the specified coordinates. -/
theorem res_conj (hx : x ∈ cyclo) : res (conj x) = (res x).adj := by
  rw [(res_eq (conj_mem hx) (conj_mem (res x).mem)).mpr (res_spec hx).conjugate]
  generalize res x = r
  have hd := conj_mem delta_mem
  simp only [Digits.val, map_add, map_mul, bit_fixed]
  rw [res_add (bit_mem _) (cyclo.mul_mem hd
    (cyclo.add_mem (bit_mem _) (cyclo.mul_mem hd (bit_mem _)))),
    res_mul hd (cyclo.add_mem (bit_mem _) (cyclo.mul_mem hd (bit_mem _))),
    res_add (bit_mem _) (cyclo.mul_mem hd (bit_mem _)), res_mul hd (bit_mem _)]
  simp [res_conj_delta, Digits.mul, Digits.add, Digits.adj, add_comm]

/-- The leading digit vanishes precisely on the principal ideal (δ). -/
theorem res_divisible (hx : x ∈ cyclo) : (res x).a = 0 ↔ Cong 1 x 0 := by
  let r := res x
  have h : Cong 1 x (bit r.a) := (res_spec hx).weaken (by decide) |>.trans
    ⟨_, cyclo.add_mem (bit_mem r.b) (cyclo.mul_mem delta_mem (bit_mem r.c)),
      by change r.val - bit r.a = _; unfold Digits.val; ring⟩
  constructor
  · intro he
    change r.a = 0 at he
    rwa [he, bit_zero] at h
  · intro hc
    rcases cases_bit r.a with he|he
    · exact he
    · rw [he, bit_one] at h
      exact (one_not_cong (h.symm.trans hc)).elim

/-- The first digit of a quotient is the third digit before dividing by √2. -/
theorem res_rTwo : res rTwo = ⟨0,0,1⟩ := by
  rw [rTwo_as_phase, res_sub phase_mem (cyclo.pow_mem phase_mem _),
    show ζ^3 = (ζ*ζ)*ζ by ring, res_mul (cyclo.mul_mem phase_mem phase_mem) phase_mem,
    res_mul phase_mem phase_mem, res_phase]
  rfl

end QatlibQuantumCircuits.ExactCT14
