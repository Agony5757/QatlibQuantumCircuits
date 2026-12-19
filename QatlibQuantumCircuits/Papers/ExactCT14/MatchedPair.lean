module

public import QatlibQuantumCircuits.Papers.ExactCT14.ResidueArithmetic
public import QatlibQuantumCircuits.Papers.ExactCT14.HadamardReduction
import Mathlib.Tactic.LinearCombination

/-!
# The two Hadamard tests on complex amplitudes

The first two digits determine whether the common exponent can be kept.
The third digit determines whether each of the two new numerators is divisible
by δ. This works entry by entry, so the same phase must be used across a row.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

variable {x y : ℂ}

/-- Equality of two low digits gives congruence modulo δ². -/
theorem two_digits (hx : x ∈ cyclo) (hy : y ∈ cyclo)
    (h₀ : (res x).a = (res y).a) (h₁ : (res x).b = (res y).b) : Cong 2 x y := by
  refine ((res_spec hx).weaken (show 2 ≤ 3 by decide)).trans
    (Cong.trans ?_ ((res_spec hy).weaken (by decide)).symm)
  refine ⟨_, cyclo.sub_mem (bit_mem (res x).c) (bit_mem (res y).c), ?_⟩
  unfold Digits.val
  rw [h₀, h₁]
  ring

/-- Lemma 4. Dividing both coordinates by √2 leaves integral results. -/
theorem matched_two (h : Cong 2 x y) (hy : y ∈ cyclo) :
    (x+y) / rTwo ∈ cyclo ∧ (x-y) / rTwo ∈ cyclo := by
  have div : ∀ {z : ℂ}, Cong 2 z 0 → z / rTwo ∈ cyclo := by
    rintro z ⟨v, hv, e⟩
    obtain ⟨u, hu, f⟩ := delta_associates.1
    rw [sub_zero, f, mul_assoc] at e
    rw [e, mul_div_cancel_left₀ _ rTwo_ne]
    exact cyclo.mul_mem hu hv
  have hd : Cong 2 (x-y) 0 := by simpa only [Cong,sub_zero] using h
  exact ⟨div ((plus_minus (by decide) x hy).trans hd), div hd⟩

/-- Multiplication by √2 shifts the lowest digit into the third position. -/
theorem shift_two (hx : x ∈ cyclo) : res (rTwo*x) = ⟨0,0,(res x).a⟩ := by
  rw [res_mul rTwo_mem hx, res_rTwo]
  simp [Digits.mul]

/-- The two outputs have the same first digit, given by the difference at the next bit. -/
theorem matched_digits (hx : x ∈ cyclo) (hy : y ∈ cyclo)
    (h₀ : (res x).a = (res y).a) (h₁ : (res x).b = (res y).b) :
    (x+y)/rTwo ∈ cyclo ∧ (x-y)/rTwo ∈ cyclo ∧
    (res ((x+y)/rTwo)).a = (res x).c + (res y).c ∧
    (res ((x-y)/rTwo)).a = (res x).c + (res y).c := by
  obtain ⟨hs, hd⟩ := matched_two (two_digits hx hy h₀ h₁) hy
  have h := shift_two hs
  have g := shift_two hd
  rw [mul_div_cancel₀ _ rTwo_ne, res_add hx hy] at h
  rw [mul_div_cancel₀ _ rTwo_ne, res_sub hx hy] at g
  exact ⟨hs, hd, (congrArg Digits.c h).symm, (congrArg Digits.c g).symm⟩

/-- Lemma 5 in the actual integral subring, with the usual normalized Hadamard.
The algebraic divisibility proof is instantiated at ℤ[ω], not at the field ℂ. -/
theorem matched_three (hx : x ∈ cyclo) (hy : y ∈ cyclo) (h : Cong 3 x y) :
    Cong 1 ((x+y) / rTwo) 0 ∧ Cong 1 ((x-y) / rTwo) 0 := by
  let w : cyclo := ⟨ζ, phase_mem⟩
  let a : cyclo := ⟨x,hx⟩
  let b : cyclo := ⟨y,hy⟩
  have hw : w^4 = -1 := Subtype.ext phase_four
  obtain ⟨v,hv,he⟩ := h
  have hd : (1+w)^3 ∣ a-b := ⟨⟨v,hv⟩, Subtype.ext he⟩
  obtain ⟨s,t,⟨u,hu⟩,⟨q,hq⟩,hs,ht⟩ := hadamard_reduction hw hd
  have ps : rTwo * (s:ℂ) = x+y := by
    rw [rTwo_as_phase]; exact congrArg Subtype.val hs
  have pt : rTwo * (t:ℂ) = x-y := by
    rw [rTwo_as_phase]; exact congrArg Subtype.val ht
  rw [← ps, ← pt, mul_div_cancel_left₀ _ rTwo_ne, mul_div_cancel_left₀ _ rTwo_ne]
  exact ⟨⟨_, u.property, by rw [sub_zero,pow_one]; exact congrArg Subtype.val hu⟩,
         ⟨_, q.property, by rw [sub_zero,pow_one]; exact congrArg Subtype.val hq⟩⟩

/-- Corollary 3 entrywise at the denominator one step below the input. -/
theorem lower_pair {k : ℕ} (hx : δ^(k+1)*x ∈ cyclo) (hy : δ^(k+1)*y ∈ cyclo)
    (h : Cong 3 (δ^(k+1)*x) (δ^(k+1)*y)) :
    δ^k*((x+y) / rTwo) ∈ cyclo ∧ δ^k*((x-y) / rTwo) ∈ cyclo := by
  obtain ⟨⟨u, hu, e⟩, ⟨v,hv,f⟩⟩ := matched_three hx hy h
  have pu : δ^k*((x+y)/rTwo) = u := by
    apply mul_left_cancel₀ delta_ne
    rw [sub_zero, pow_one] at e
    rw [← e]; ring
  have pv : δ^k*((x-y)/rTwo) = v := by
    apply mul_left_cancel₀ delta_ne
    rw [sub_zero, pow_one] at f
    rw [← f]; ring
  rwa [pu,pv, and_iff_right hu]

end QatlibQuantumCircuits.ExactCT14
