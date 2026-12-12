module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Fintype.Pi
public import QatlibQuantumCircuits.Papers.GraphicalCss23.CssOrthogonality

/-! # Orthogonality of graph-code words with distinct classical labels

Wu, Cheng and Zeng, arXiv:2304.08363v3, §II, Eqs. (3)–(5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCode24

open GraphicalCss23
open scoped Matrix BigOperators

private theorem sign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  have bits : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have twice : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> simp [paritySign, twice]

private def character {V : Type*} [Fintype V] (a : V → ZMod 2) : AddChar (V → ZMod 2) ℂ where
  toFun x := paritySign (a ⬝ᵥ x)
  map_zero_eq_one' := by simp [paritySign]
  map_add_eq_mul' x y := by rw [dotProduct_add, sign_add]

/-- Every nonzero mask has a zero total character sum over all computational labels. -/
theorem character_sum_zero {V : Type*} [Fintype V] [DecidableEq V] (a : V → ZMod 2) (ha : a ≠ 0) :
    (∑ x : V → ZMod 2, paritySign (a ⬝ᵥ x)) = 0 := by
  classical
  change (∑ x, character a x) = 0
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro trivial
  obtain ⟨v, nonzero⟩ : ∃ v, a v ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have ev := congrArg (fun χ : AddChar (V → ZMod 2) ℂ => χ (Pi.single v 1)) trivial
  norm_num [character, dotProduct_single_one, paritySign, nonzero] at ev

/-- A graph-code word before the common normalization, with a common graph-state sign and
a linear phase from the classical codeword. -/
def codeword {V : Type*} [Fintype V] (graphPhase : (V → ZMod 2) → ZMod 2)
    (mask x : V → ZMod 2) : ℂ :=
  paritySign (graphPhase x) * paritySign (mask ⬝ᵥ x)

/-- Distinct classical masks yield orthogonal graph-code words for every common graph sign. -/
theorem codewords_orthogonal {V : Type*} [Fintype V] [DecidableEq V]
    (graphPhase : (V → ZMod 2) → ZMod 2) {a b : V → ZMod 2} (h : a ≠ b) :
    (∑ x : V → ZMod 2, (starRingEnd ℂ) (codeword graphPhase a x) * codeword graphPhase b x) = 0 := by
  have starSign (z : ZMod 2) : (starRingEnd ℂ) (paritySign z) = paritySign z := by
    unfold paritySign
    split <;> simp
  have squareSign (z : ZMod 2) : paritySign z * paritySign z = 1 := by
    unfold paritySign
    split <;> simp
  have twice : b + b = 0 := by
    funext i
    change b i + b i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have nonzero : a + b ≠ 0 := by
    intro same
    apply h
    simpa [add_assoc, twice] using congrArg (fun v : V → ZMod 2 => v + b) same
  calc
    _ = ∑ x : V → ZMod 2, paritySign ((a + b) ⬝ᵥ x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [codeword, map_mul, starSign, add_dotProduct, sign_add]
      rw [mul_mul_mul_comm, squareSign, one_mul]
    _ = 0 := character_sum_zero (a + b) nonzero

end QatlibQuantumCircuits.GraphCode24
