module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! # Finite laws for prefix products in approximate benchmarking

França and Hashagen, arXiv:1803.03621v2, Eq. (16), Theorem 17 and Appendix C.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxRb18

open scoped BigOperators

/-- In execution order the second cumulative gate is the second increment times the first. -/
def twoPrefixes {G : Type*} [Group G] : G × G ≃ G × G where
  toFun gates := (gates.1, gates.2 * gates.1)
  invFun prefixes := (prefixes.1, prefixes.2 * prefixes.1⁻¹)
  left_inv gates := by simp [mul_assoc]
  right_inv prefixes := by simp [mul_assoc]

/-- The exact change of coordinates from two increments to their cumulative products
preserves the total variation from a uniform law, written without the common factor one half. -/
theorem two_prefixes_variation {G : Type*} [Group G] [Fintype G]
    (p q : G → ℝ) (uniformMass : ℝ) :
    (∑ word : G × G, |p word.1 * q word.2 - uniformMass|) =
      ∑ path : G × G, |p path.1 * q (path.2 * path.1⁻¹) - uniformMass| := by
  apply Fintype.sum_equiv twoPrefixes
  intro word
  simp [twoPrefixes, mul_assoc]

/-- The variation of two independently sampled increments is bounded by the sum of
the marginal variations, in the unnormalized form of Eq. (16). -/
theorem independent_variation_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p p₀ : X → ℝ) (q q₀ : Y → ℝ)
    (hq : ∀ y, 0 ≤ q y) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (unitQ : ∑ y, q y = 1) (unitP₀ : ∑ x, p₀ x = 1) :
    (∑ word : X × Y, |p word.1 * q word.2 - p₀ word.1 * q₀ word.2|) ≤
      (∑ x, |p x - p₀ x|) + ∑ y, |q y - q₀ y| := by
  have bound (x : X) (y : Y) :
      |p x * q y - p₀ x * q₀ y| ≤ |p x - p₀ x| * q y + p₀ x * |q y - q₀ y| := by
    have identity : p x * q y - p₀ x * q₀ y =
        (p x - p₀ x) * q y + p₀ x * (q y - q₀ y) := by
      ring
    rw [identity]
    simpa [abs_mul, abs_of_nonneg (hq y), abs_of_nonneg (hp₀ x)] using
      abs_add_le ((p x - p₀ x) * q y) (p₀ x * (q y - q₀ y))
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x, ∑ y, (|p x - p₀ x| * q y + p₀ x * |q y - q₀ y|) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => bound x y
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, unitQ, mul_one,
        ← Finset.sum_mul, unitP₀, one_mul]

end QatlibQuantumCircuits.ApproxRb18
