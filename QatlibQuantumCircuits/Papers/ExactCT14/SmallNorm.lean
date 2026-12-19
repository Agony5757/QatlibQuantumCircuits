module

public import QatlibQuantumCircuits.Papers.ExactCT14.Congruence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Small cyclotomic norms

The two real embeddings of the squared norm have average equal to the integral
sum of squares. At mass one the irrational coefficient vanishes. At mass zero
or two the numerator is divisible by δ. This avoids any rounding of √2.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open scoped ComplexConjugate

/-- Coordinates in increasing order of the phase. -/
structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Coeff

def val (p : Coeff) := coord p.a p.b p.c p.d

theorem of_mem {x : ℂ} (hx : x ∈ cyclo) : ∃ p : Coeff, x = p.val := by
  obtain ⟨a,b,c,d,e⟩ := coords hx
  exact ⟨⟨a,b,c,d⟩,e⟩

/-- Rational coordinate of the squared norm. -/
def mass (p : Coeff) : ℤ := p.a^2 + p.b^2 + p.c^2 + p.d^2

/-- Coefficient of √2 in the squared norm. -/
def cross (p : Coeff) : ℤ := p.a*p.b + p.b*p.c + p.c*p.d - p.d*p.a

/-- Ordinary squared norm. -/
def ordinary (p : Coeff) : ℝ := p.mass + p.cross * Real.sqrt 2

/-- Squared norm under the other real embedding of the real subfield. -/
def second (p : Coeff) : ℝ := p.mass - p.cross * Real.sqrt 2

/-- The conjugation fixing i and reversing √2 negates the two odd powers. -/
def other (p : Coeff) : Coeff := ⟨p.a, -p.b, p.c, -p.d⟩

theorem norm (p : Coeff) : conj p.val * p.val = (p.mass : ℂ) + p.cross * rTwo :=
  coord_norm _ _ _ _

theorem ordinary_eq (p : Coeff) : p.ordinary = Complex.normSq p.val := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, norm]
  unfold ordinary rTwo
  push_cast
  rfl

theorem second_eq (p : Coeff) : p.second = Complex.normSq p.other.val := by
  rw [← ordinary_eq]
  unfold ordinary second
  simp only [other, mass, cross]
  push_cast
  ring

theorem mass_nonneg (p : Coeff) : 0 ≤ p.mass := by unfold mass; positivity

theorem mass_zero (p : Coeff) (h : p.mass = 0) : p.val = 0 := by
  unfold mass at h
  have ha := sq_eq_zero_iff.mp (show p.a^2=0 by nlinarith [sq_nonneg p.b,sq_nonneg p.c,sq_nonneg p.d])
  have hb := sq_eq_zero_iff.mp (show p.b^2=0 by nlinarith [sq_nonneg p.c,sq_nonneg p.d])
  have hc := sq_eq_zero_iff.mp (show p.c^2=0 by nlinarith [sq_nonneg p.d])
  have hd := sq_eq_zero_iff.mp (show p.d^2=0 by nlinarith)
  simp [val, coord, ha, hb, hc, hd]

private theorem signed_phase {z : ℤ} (hz : z^2 = 1) {n : ℕ} (hn : n < 4) :
    ∃ m < 8, z * ζ^n = ζ^m := by
  rcases sq_eq_one_iff.mp hz with rfl|rfl
  · exact ⟨n,by omega,by simp⟩
  · exact ⟨4+n,by omega,by rw [pow_add,phase_four]; simp⟩

/-- At mass one exactly one signed basis coefficient remains. -/
theorem mass_one (p : Coeff) (h : p.mass = 1) :
    p.cross = 0 ∧ ∃ m < 8, p.val = ζ^m := by
  have a0 := sq_nonneg p.a
  have b0 := sq_nonneg p.b
  have c0 := sq_nonneg p.c
  have d0 := sq_nonneg p.d
  unfold mass at h
  by_cases ha : p.a = 0
  · by_cases hb : p.b = 0
    · by_cases hc : p.c = 0
      · have hd : p.d^2 = 1 := by simpa [ha,hb,hc] using h
        simpa [val, coord, cross, ha,hb,hc] using signed_phase hd (n:=3) (by decide)
      · have hc' : 0 < p.c^2 := sq_pos_of_ne_zero hc
        rw [ha,hb] at h
        have hd := sq_eq_zero_iff.mp (show p.d^2=0 by omega)
        simpa [val, coord, cross, ha,hb,hd] using
          signed_phase (z:=p.c) (by omega) (n:=2) (by decide)
    · have hb' : 0 < p.b^2 := sq_pos_of_ne_zero hb
      rw [ha] at h
      have hc := sq_eq_zero_iff.mp (show p.c^2=0 by omega)
      have hd := sq_eq_zero_iff.mp (show p.d^2=0 by omega)
      simpa [val, coord, cross, ha,hc,hd] using
        signed_phase (z:=p.b) (by omega) (n:=1) (by decide)
  · have ha' : 0 < p.a^2 := sq_pos_of_ne_zero ha
    have hb := sq_eq_zero_iff.mp (show p.b^2=0 by omega)
    have hc := sq_eq_zero_iff.mp (show p.c^2=0 by omega)
    have hd := sq_eq_zero_iff.mp (show p.d^2=0 by omega)
    simpa [val, coord, cross, hb,hc,hd] using
      signed_phase (z:=p.a) (by omega) (n:=0) (by decide)

/-- Even mass implies an even sum of coefficients. -/
theorem mass_even (p : Coeff) (h : p.mass % 2 = 0) : Cong 1 p.val 0 := by
  have hs (a : ℤ) : a^2 % 2 = a % 2 := by
    rw [pow_two, Int.mul_emod]
    rcases show a%2 = 0 ∨ a%2=1 by omega with h|h <;> rw [h] <;> decide
  unfold mass at h
  apply even_divides
  have := hs p.a
  have := hs p.b
  have := hs p.c
  have := hs p.d
  omega

/-- Numerator form of Lemma 3. The two bounds are multiplied by the respective
squared norms of δ. -/
theorem small_divisible (p : Coeff) (h : p.ordinary ≤ 2 + Real.sqrt 2)
    (g : p.second ≤ 2 - Real.sqrt 2) : Cong 1 p.val 0 := by
  unfold ordinary at h
  unfold second at g
  have h2 : p.mass ≤ 2 := by
    have : (p.mass : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  have h1 : p.mass ≠ 1 := by
    intro h1
    rw [h1, (p.mass_one h1).1] at g
    norm_num at g
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  apply p.mass_even
  have := p.mass_nonneg
  omega

/-- If a scalar of exponent one satisfies the two norm bounds then it already
has exponent zero. This excludes one as its least exponent. -/
theorem scalar_integral {x : ℂ} (p : Coeff) (e : δ*x = p.val)
    (h : p.ordinary ≤ 2 + Real.sqrt 2) (g : p.second ≤ 2 - Real.sqrt 2) : x ∈ cyclo := by
  obtain ⟨u, hu, he⟩ := p.small_divisible h g
  rw [← e, sub_zero, pow_one] at he
  rwa [mul_left_cancel₀ delta_ne he]

end Coeff

end QatlibQuantumCircuits.ExactCT14
