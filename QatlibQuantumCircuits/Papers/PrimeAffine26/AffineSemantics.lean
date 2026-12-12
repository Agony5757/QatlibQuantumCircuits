module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Affine label semantics and uniqueness of affine coordinates

Blake, arXiv:2603.06466v4, §2.1, Lemma 2, and Lemma 4.
The affine matrix formulas work over any ring, including the prime field.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PrimeAffine26

open scoped Matrix

variable {R V : Type*} [Ring R] [Fintype V]

/-- Evaluate the linear map and then apply the translation on computational-basis labels. -/
def eval (A : Matrix V V R) (b x : V → R) : V → R :=
  A *ᵥ x + b

/-- Composition multiplies the linear parts and transports the first translation
through the second linear map. -/
theorem eval_comp (A B : Matrix V V R) (a b x : V → R) :
    eval B b (eval A a x) = eval (B * A) (B *ᵥ a + b) x := by
  simp [eval, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The basis-label function determines both the translation and all entries of
the linear part of an affine map. -/
theorem eval_injective [DecidableEq V] {A B : Matrix V V R} {a b : V → R}
    (same : ∀ x, eval A a x = eval B b x) : A = B ∧ a = b := by
  have hab : a = b := by simpa [eval] using same 0
  subst b
  refine ⟨?_, rfl⟩
  ext i j
  have hj := congrFun (same (Pi.single j 1)) i
  simpa [eval, Matrix.mulVec_single_one] using hj

/-- The quadratic binomial coordinate used in the phase calculus for odd primes. -/
def binomTwo {K : Type*} [Field K] (x : K) : K :=
  x * (x - 1) / 2

/-- Adding input coordinates transports a quadratic binomial coordinate to the two
individual coordinates and the mixed quadratic term. -/
theorem binomTwo_add {K : Type*} [Field K] (h : (2 : K) ≠ 0) (x y : K) :
    binomTwo (x + y) = binomTwo x + binomTwo y + x * y := by
  unfold binomTwo
  field_simp
  ring

/-- Scaling the input transports a quadratic binomial coordinate to its scaled
quadratic coordinate plus a linear correction. -/
theorem binomTwo_scale {K : Type*} [Field K] (h : (2 : K) ≠ 0) (k x : K) :
    binomTwo (k * x) = k ^ 2 * binomTwo x + binomTwo k * x := by
  unfold binomTwo
  field_simp
  ring

end QatlibQuantumCircuits.PrimeAffine26
