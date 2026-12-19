module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.FiveWireRank
public import QatlibQuantumCircuits.Papers.ApproxDiag24.TinySine

/-!
# All twenty entries of Table 2

Only the published precision of the coefficients is used. The error
interval is one unit on the last printed decimal place.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FiveWire

open Finset

def four : List (ℕ × Finset I) :=
  [(358,{8,17,21,25}), (385,{5,8,17,21}), (404,{5,8,21,25}), (412,{8,14,17,21}),
   (428,{5,17,21,25}), (430,{8,14,21,25}), (445,{5,8,17,25}), (453,{5,8,14,21}),
   (453,{14,17,21,25}), (461,{8,17,21,30}), (468,{8,14,17,25}), (474,{5,14,17,21}),
   (477,{8,21,25,30}), (489,{5,8,14,17}), (490,{5,14,21,25}), (498,{5,8,21,30}),
   (498,{17,21,25,30}), (504,{5,8,14,25}), (512,{8,17,25,30}), (517,{5,17,21,30})]

theorem matching_ids : four.take 2 = [(358,firstFour),(385,nextFour)] ∧ four.length = 20 :=
  by decide +kernel

theorem endpoints : ∀ r ∈ four,
    r.2.card = 4 ∧ ∑ i ∈ r.2, mag i ≤ 2000 ∧ 1 ≤ r.1 ∧
      1200 * (r.1-1)^2 < 299 * total r.2 ∧ total r.2 < 4 * (r.1+1)^2 := by decide +kernel

theorem all_four (e : I ≃ R) {b : ℕ} {A : Finset I} (h : (b,A) ∈ four) :
    |discrepancy e A - (b:ℝ)/10000| < 1/10000 := by
  obtain ⟨_,hs,hb,hl,hr⟩ := endpoints _ h
  change 1 ≤ b at hb
  have ha : ∑ s ∈ A.image e, |angles e s| ≤ 1/5 := by
    rw [sum_image e.injective.injOn]
    simp only [magnitudes,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
    have ht : (↑(∑ i ∈ A, mag i):ℝ) ≤ 2000 := by exact_mod_cast hs
    linarith
  have hm : 299/1200 * ((total A:ℝ)/100000000) ≤ discrepancy e A ^ 2 := by
    rw [← energy_scaled]
    exact tiny_lower (angles e) _ ha
  have hl' : 1200 * ((b:ℝ)-1)^2 < 299 * total A := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hb]
    exact_mod_cast hl
  have hr' : (total A:ℝ) < 4 * ((b:ℝ)+1)^2 := by exact_mod_cast hr
  have h₁ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₂ : 0 ≤ discrepancy e A := error_nonneg _ _
  rw [abs_lt]
  constructor <;> nlinarith [upper e A]

end QatlibQuantumCircuits.ApproxDiag24.FiveWire
