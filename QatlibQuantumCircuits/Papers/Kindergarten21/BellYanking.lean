module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-! # The unnormalized cup–cap identity

Coecke, Horsman, Kissinger and Wang, arXiv:2102.10984v1, Eq. (1)
and the immediately following teleportation identity.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Kindergarten21

/-- The incoming wire tensored with the unnormalized Bell cup. -/
def wireCup {A R : Type*} [DecidableEq A] [Zero R] [One R] :
    Matrix (A × A × A) A R :=
  Matrix.of fun abc i => if abc.1 = i ∧ abc.2.1 = abc.2.2 then 1 else 0

/-- The unnormalized Bell cap tensored with the outgoing wire. -/
def capWire {A R : Type*} [DecidableEq A] [Zero R] [One R] :
    Matrix A (A × A × A) R :=
  Matrix.of fun o abc => if abc.1 = abc.2.1 ∧ abc.2.2 = o then 1 else 0

/-- The cap–cup contraction reproduces the original wire exactly,
for each finite computational basis and any semiring of scalars. -/
theorem cap_cup_id {A R : Type*} [Fintype A] [DecidableEq A] [Semiring R] :
    capWire * wireCup = (1 : Matrix A A R) := by
  ext o i
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i, i, i)]
  · by_cases same : o = i
    · subst o
      simp [capWire, wireCup]
    · simp [capWire, wireCup, same, Ne.symm same]
  · rintro ⟨a, b, c⟩ outside
    by_cases left : a = b ∧ c = o
    · by_cases right : a = i ∧ b = c
      · obtain ⟨ai, bc⟩ := right
        have bi : b = i := left.1.symm.trans ai
        have ci : c = i := bc.symm.trans bi
        exact (outside (by simp [ai, bi, ci])).elim
      · simp [capWire, wireCup, right]
    · simp [capWire, wireCup, left]

end QatlibQuantumCircuits.Kindergarten21
