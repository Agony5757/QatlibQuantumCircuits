module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A basis function arrow records fiber counts

Carette, D'Anello and Perdrix, arXiv:2104.01043v2, §2.1, Lemma 4.
Balanced function arrows are characterized by the cardinalities of
their fibers.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ScaleOracle21

open Matrix

/-- The matrix of a deterministic function on computational-basis labels. -/
def arrow {Input Output : Type*} [DecidableEq Output] (f : Input → Output) :
    Matrix Output Input ℕ :=
  Matrix.of fun output input => if f input = output then 1 else 0

/-- Composing the arrow with its transpose counts the preimages of
each output along the diagonal and gives zero off that diagonal. -/
theorem arrow_fiber_gram {Input Output : Type*} [Fintype Input] [DecidableEq Output]
    (f : Input → Output) :
    arrow f * (arrow f)ᵀ = Matrix.diagonal (fun output => (Finset.univ.filter fun i => f i = output).card) := by
  ext row col
  rw [Matrix.mul_apply]
  by_cases same : row = col
  · subst col
    calc
      _ = ∑ i, (if f i = row then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases accepted : f i = row <;> simp [arrow, accepted]
      _ = _ := by simp [Matrix.diagonal]
  · have termZero (i : Input) : (arrow f) row i * (arrow f)ᵀ i col = 0 := by
      by_cases target : f i = row
      · simp [arrow, target, same]
      · simp [arrow, target]
    rw [Finset.sum_eq_zero fun i _ => termZero i]
    simp [Matrix.diagonal, same]

/-- A balanced function with common fiber size k gives k times the identity. -/
theorem balanced_arrow {Input Output : Type*} [Fintype Input] [DecidableEq Output]
    (f : Input → Output) (k : ℕ)
    (balanced : ∀ y, (Finset.univ.filter fun i => f i = y).card = k) :
    arrow f * (arrow f)ᵀ = k • (1 : Matrix Output Output ℕ) := by
  rw [arrow_fiber_gram]
  ext i j
  by_cases same : i = j <;> simp [balanced, Matrix.diagonal, same]

/-- The scalar identity equation also implies that all output fibers
have the asserted cardinality. -/
theorem balanced_iff_arrow {Input Output : Type*} [Fintype Input] [DecidableEq Output]
    (f : Input → Output) (k : ℕ) :
    (∀ y, (Finset.univ.filter fun i => f i = y).card = k) ↔
      arrow f * (arrow f)ᵀ = k • (1 : Matrix Output Output ℕ) := by
  refine ⟨balanced_arrow f k, ?_⟩
  intro eq y
  rw [arrow_fiber_gram] at eq
  have same := congrArg (fun m : Matrix Output Output ℕ => m y y) eq
  simpa using same

/-- A left inverse given by transpose characterizes injectivity of the
underlying function. -/
theorem injective_iff_arrow_left_inverse {Input Output : Type*}
    [Fintype Output] [DecidableEq Output] [DecidableEq Input] (f : Input → Output) :
    Function.Injective f ↔ (arrow f)ᵀ * arrow f = 1 := by
  have inputGram (i j : Input) :
      ((arrow f)ᵀ * arrow f) i j = if f i = f j then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (f i)]
    · simp [arrow, eq_comm]
    · intro y other
      simp [arrow, Ne.symm other]
  constructor
  · intro injective
    ext i j
    rw [inputGram, Matrix.one_apply]
    simp [injective.eq_iff]
  · intro identity i j same
    by_contra different
    have value := inputGram i j
    rw [identity, Matrix.one_apply, ite_eq_right different, ite_eq_left same] at value
    exact Nat.zero_ne_one value

end QatlibQuantumCircuits.ScaleOracle21
