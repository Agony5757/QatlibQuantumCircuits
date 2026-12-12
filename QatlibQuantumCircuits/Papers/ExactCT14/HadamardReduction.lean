module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two-entry Hadamard denominator reduction

Russell, arXiv:1408.6202v1, §3.3, Lemma 5. In the cyclotomic integer ring,
`w` represents ω, `w - w^3` represents √2, and `1 + w` represents δ.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14

/-- If two ring entries are congruent modulo δ³, their Hadamard sum and difference have integral
quotients by √2, both divisible by δ. The proof uses only the cyclotomic relation ω⁴ = -1. -/
theorem hadamard_reduction {R : Type*} [CommRing R] {w a b : R}
    (hw : w ^ 4 = -1) (hab : (1 + w) ^ 3 ∣ a - b) :
    ∃ x y : R, (1 + w) ∣ x ∧ (1 + w) ∣ y ∧
      (w - w ^ 3) * x = a + b ∧ (w - w ^ 3) * y = a - b := by
  have hdelta : (1 + w) ^ 2 = (w - w ^ 3) * (1 + w + w ^ 2) := by
    linear_combination (w + 1) * hw
  have hsqrt : (w - w ^ 3) ^ 2 = 2 := by
    linear_combination (w ^ 2 - 2) * hw
  have hs : w - w ^ 3 = (1 + w) * (w - w ^ 2) := by ring
  obtain ⟨c, hc⟩ := hab
  have hdiff : (w - w ^ 3) * ((1 + w) * ((1 + w + w ^ 2) * c)) = a - b := by
    calc
      _ = ((w - w ^ 3) * (1 + w + w ^ 2)) * (1 + w) * c := by ring
      _ = _ := by rw [← hdelta, hc]; ring
  have hadd : (w - w ^ 3) * ((1 + w) * ((w - w ^ 2) * b)) = 2 * b := by
    calc
      _ = (w - w ^ 3) * ((1 + w) * (w - w ^ 2)) * b := by ring
      _ = _ := by rw [← hs, ← pow_two, hsqrt]
  refine ⟨(1 + w) * ((1 + w + w ^ 2) * c + (w - w ^ 2) * b),
    (1 + w) * ((1 + w + w ^ 2) * c), dvd_mul_right _ _, dvd_mul_right _ _, ?_, hdiff⟩
  rw [mul_add, mul_add, hdiff, hadd]
  ring

end QatlibQuantumCircuits.ExactCT14
