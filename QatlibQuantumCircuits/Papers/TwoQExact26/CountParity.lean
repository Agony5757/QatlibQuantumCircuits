module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Parity certificates for exact two-qubit synthesis

Glaudell et al., arXiv:2601.19166v1, Theorem 4.2.
The homomorphism is the abstract certificate supplied by a presentation with
even T-count relations.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TwoQExact26

/-- A word's additive T-count parity is the image of its semantic product when a
parity homomorphism agrees with the specified generator costs. -/
theorem word_parity {G S : Type*} [Monoid G]
    (eval : S → G) (count : S → ℕ) (parity : G →* Multiplicative (ZMod 2))
    (agrees : ∀ s, parity (eval s) = Multiplicative.ofAdd (count s : ZMod 2))
    (word : List S) :
    parity ((word.map eval).prod) = Multiplicative.ofAdd ((word.map count).sum : ZMod 2) := by
  induction word with
  | nil => simp
  | cons s word ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, agrees, ih, List.sum_cons, Nat.cast_add]
    rfl

/-- Semantic collisions between candidate words preserve T-count parity under that certificate. -/
theorem collision_parity {G S : Type*} [Monoid G]
    (eval : S → G) (count : S → ℕ) (parity : G →* Multiplicative (ZMod 2))
    (agrees : ∀ s, parity (eval s) = Multiplicative.ofAdd (count s : ZMod 2))
    (left right : List S) (same : (left.map eval).prod = (right.map eval).prod) :
    ((left.map count).sum : ZMod 2) = ((right.map count).sum : ZMod 2) := by
  have h := congrArg parity same
  rw [word_parity eval count parity agrees, word_parity eval count parity agrees] at h
  exact congrArg Multiplicative.toAdd h

end QatlibQuantumCircuits.TwoQExact26
