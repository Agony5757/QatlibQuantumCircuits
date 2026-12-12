module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum

/-! # Character projectors for an order-two representation

Claes, Rieffel and Wang, arXiv:2011.00007v2, Fact 2, Eq. (7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CharacterRb21

/-- The trivial character average of the two-element group. -/
noncomputable def trivialProjector {A : Type*} [Ring A] [Algebra ℂ A] (u : A) : A :=
  (1 / 2 : ℂ) • (1 + u)

/-- The sign character average of the two-element group. -/
noncomputable def signProjector {A : Type*} [Ring A] [Algebra ℂ A] (u : A) : A :=
  (1 / 2 : ℂ) • (1 - u)

/-- With the order-two representation relation, the two character averages
are complementary and have zero cross product. -/
theorem order_two_complement {A : Type*} [Ring A] [Algebra ℂ A] (u : A)
    (square : u * u = 1) :
    trivialProjector u + signProjector u = 1 ∧ trivialProjector u * signProjector u = 0 := by
  constructor
  · unfold trivialProjector signProjector
    rw [← smul_add, show (1 + u) + (1 - u) = (2 : ℂ) • (1 : A) by
      rw [two_smul]
      abel, smul_smul]
    norm_num
  · unfold trivialProjector signProjector
    rw [smul_mul_smul_comm, show (1 + u) * (1 - u) = 1 - u * u by noncomm_ring,
      square, sub_self, smul_zero]

/-- Both order-two character averages are projectors. -/
theorem order_two_idempotent {A : Type*} [Ring A] [Algebra ℂ A] (u : A)
    (square : u * u = 1) :
    trivialProjector u * trivialProjector u = trivialProjector u ∧
      signProjector u * signProjector u = signProjector u := by
  obtain ⟨partition, cross⟩ := order_two_complement u square
  constructor
  · have h := congrArg (fun x => trivialProjector u * x) partition
    simpa only [mul_add, cross, add_zero, mul_one] using h
  · have h := congrArg (fun x => x * signProjector u) partition
    simpa only [add_mul, cross, zero_add, one_mul] using h

end QatlibQuantumCircuits.CharacterRb21
