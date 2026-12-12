module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Finite-group symmetrization

Bouland and Ozols, arXiv:1712.09798v2, Eq. (10) and Appendix A, Claim 1.
An honest representation acts by conjugation through its image in the units.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.SkIrrep17

/-- The unnormalized sum of the conjugates of a matrix by a finite group. -/
def conjugateSum {G : Type*} [Group G] [Fintype G] {A : Type*} [Semiring A]
    (representation : G →* Aˣ) (x : A) : A :=
  ∑ g : G, (representation g : A) * x * (representation g⁻¹ : A)

/-- Left translation of the summation index proves invariance of the twirl. -/
theorem conjugateSum_invariant {G : Type*} [Group G] [Fintype G]
    {A : Type*} [Semiring A] (representation : G →* Aˣ) (x : A) (h : G) :
    (representation h : A) * conjugateSum representation x * (representation h⁻¹ : A) =
      conjugateSum representation x := by
  classical
  simp only [conjugateSum, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  change (representation h : A) * ((representation g : A) * x * (representation g⁻¹ : A)) *
    (representation h⁻¹ : A) = (representation (h * g) : A) * x * (representation (h * g)⁻¹ : A)
  simp only [mul_inv_rev, map_mul, Units.val_mul, mul_assoc]

/-- The twirl lies in the commutant of the representation. -/
theorem conjugateSum_commutes {G : Type*} [Group G] [Fintype G]
    {A : Type*} [Semiring A] (representation : G →* Aˣ) (x : A) (h : G) :
    (representation h : A) * conjugateSum representation x =
      conjugateSum representation x * (representation h : A) := by
  have cancel : (representation h⁻¹ : A) * (representation h : A) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have invariant := congrArg (fun y : A => y * (representation h : A))
    (conjugateSum_invariant representation x h)
  simpa only [mul_assoc, cancel, mul_one] using invariant

/-- Conjugation preserves trace, so the unnormalized twirl multiplies the
trace by the order of the group. -/
theorem trace_conjugateSum {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (representation : G →* (Matrix ι ι ℂ)ˣ)
    (x : Matrix ι ι ℂ) :
    Matrix.trace (conjugateSum representation x) = (Fintype.card G : ℂ) * Matrix.trace x := by
  classical
  have termTrace (g : G) : Matrix.trace ((representation g : Matrix ι ι ℂ) * x *
      (representation g⁻¹ : Matrix ι ι ℂ)) = Matrix.trace x := by
    have cancel : (representation g⁻¹ : Matrix ι ι ℂ) * (representation g : Matrix ι ι ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [Matrix.trace_mul_comm, ← mul_assoc, cancel, one_mul]
  simp only [conjugateSum, Matrix.trace_sum, termTrace, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- If the representation has scalar commutant, the twirl is the scalar
specified by its trace, with the normalization in the source's Eq. (10). -/
theorem conjugateSum_eq_trace_smul {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (representation : G →* (Matrix ι ι ℂ)ˣ)
    (scalarCommutant : ∀ y : Matrix ι ι ℂ,
      (∀ g : G, (representation g : Matrix ι ι ℂ) * y = y * (representation g : Matrix ι ι ℂ)) →
        ∃ a : ℂ, y = a • (1 : Matrix ι ι ℂ))
    (x : Matrix ι ι ℂ) :
    conjugateSum representation x =
      ((Fintype.card G : ℂ) * Matrix.trace x / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨a, ha⟩ := scalarCommutant _ (conjugateSum_commutes representation x)
  have htrace := trace_conjugateSum representation x
  rw [ha, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htrace
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ha, (eq_div_iff hcard).2 htrace]

end QatlibQuantumCircuits.SkIrrep17
