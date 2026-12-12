module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic

/-! # Powers of the two sectors in the mirror-benchmarking model

Mayer and collaborators, arXiv:2108.10431v2, Eq. (13) and Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MirrorRb23

/-- On complementary projector blocks a depth step multiplies only the
coefficient in the traceless block. -/
theorem projector_step {A : Type*} [Ring A] [Algebra ℝ A] (P Q : A)
    (pp : P * P = P) (qq : Q * Q = Q) (pq : P * Q = 0) (qp : Q * P = 0)
    (u f : ℝ) :
    (P + u • Q) * (P + f • Q) = P + (u * f) • Q := by
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    pp, qq, pq, qp, smul_zero, add_zero, zero_add, smul_smul, mul_comm f u]

/-- Starting from the first nontrivial block coefficient, each extra layer
contributes exactly one additional power of the traceless decay. -/
theorem projector_depth {A : Type*} [Ring A] [Algebra ℝ A] (P Q : A)
    (pp : P * P = P) (qq : Q * Q = Q) (pq : P * Q = 0) (qp : Q * P = 0)
    (u f : ℝ) (depth : ℕ) :
    (P + u • Q) ^ depth * (P + f • Q) = P + (u ^ depth * f) • Q := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [pow_succ', mul_assoc, ih, projector_step P Q pp qq pq qp, pow_succ', mul_assoc]

end QatlibQuantumCircuits.MirrorRb23
