module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card

/-! # Convolution and the one-dimensional Fourier block

Merkel, Pritchett and Fong, arXiv:1804.05951v3, Eqs. (4) and (7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RbFourier19

open scoped BigOperators

/-- The ordered finite convolution before dividing by group size. -/
def convolutionSum {G A : Type*} [Group G] [Fintype G] [Semiring A]
    (left right : G → A) (g : G) : A :=
  ∑ h, left (g * h⁻¹) * right h

/-- The one-dimensional Fourier block before dividing by group size.
The conjugated character in the source can be supplied as the homomorphism. -/
def characterSum {G A : Type*} [Group G] [Fintype G] [Semiring A] [Algebra ℂ A]
    (χ : G →* ℂ) (f : G → A) : A :=
  ∑ g, χ g • f g

/-- A finite change of variables turns the character block of convolution into
the ordered product of the two character blocks. -/
theorem character_sum_convolution {G A : Type*} [Group G] [Fintype G] [Semiring A]
    [Algebra ℂ A] (χ : G →* ℂ) (f g : G → A) :
    characterSum χ (convolutionSum f g) = characterSum χ f * characterSum χ g := by
  unfold characterSum convolutionSum
  rw [Finset.mul_sum]
  simp only [Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ ?_
  intro x
  change χ x • (f (x * h⁻¹) * g h) =
    (χ (x * h⁻¹) • f (x * h⁻¹)) * (χ h • g h)
  rw [smul_mul_smul_comm, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Including both inverse-cardinality factors gives the source's normalized
one-dimensional Fourier product for probability averages. -/
theorem character_average_convolution {G A : Type*} [Group G] [Fintype G] [Semiring A]
    [Algebra ℂ A] (χ : G →* ℂ) (f g : G → A) :
    (Fintype.card G : ℂ)⁻¹ • characterSum χ
        (fun x => (Fintype.card G : ℂ)⁻¹ • convolutionSum f g x) =
      ((Fintype.card G : ℂ)⁻¹ • characterSum χ f) *
        ((Fintype.card G : ℂ)⁻¹ • characterSum χ g) := by
  let c := (Fintype.card G : ℂ)⁻¹
  have pull : characterSum χ (fun x => c • convolutionSum f g x) =
      c • characterSum χ (convolutionSum f g) := by
    simp only [characterSum, Finset.smul_sum, smul_comm (χ _) c]
  change c • characterSum χ (fun x => c • convolutionSum f g x) =
    (c • characterSum χ f) * (c • characterSum χ g)
  rw [pull, character_sum_convolution, smul_mul_smul_comm, smul_smul]

end QatlibQuantumCircuits.RbFourier19
