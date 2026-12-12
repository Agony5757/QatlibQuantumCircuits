module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Logic.Equiv.Prod

/-! # Frobenius norm under the noise tensor realignment

Huang, Guan, Fang and Ying, arXiv:2503.10340v2, §IV, Figure 5 and Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NoisyApprox25

open scoped Matrix.Norms.Frobenius BigOperators

/-- Move the second index to the third position in the four-index representation. -/
def realign {A B C D : Type*} (M : Matrix (A × B) (C × D) ℂ) :
    Matrix (A × C) (B × D) ℂ :=
  fun r c => M (r.1, c.1) (r.2, c.2)

/-- Realignment preserves the Frobenius norm, before any singular values are truncated. -/
theorem realign_frobenius {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M : Matrix (A × B) (C × D) ℂ) : ‖realign M‖ = ‖M‖ := by
  simp only [Matrix.frobenius_norm_def]
  congr 1
  simpa only [Fintype.sum_prod_type, realign, Equiv.prodProdProdComm, Equiv.coe_fn_mk] using
    (Equiv.prodProdProdComm A C B D).sum_comp
      (fun p : (A × B) × (C × D) => ‖M p.1 p.2‖ ^ 2)

/-- Realigning an approximation and its target preserves the Frobenius error. -/
theorem realign_preserves_error {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M N : Matrix (A × B) (C × D) ℂ) : ‖realign M - realign N‖ = ‖M - N‖ :=
  realign_frobenius (M - N)

/-- In the rearranged layout, the identity is the outer product of two equality vectors. -/
theorem realign_identity {A B : Type*} [DecidableEq A] [DecidableEq B] :
    realign (1 : Matrix (A × B) (A × B) ℂ) =
      Matrix.vecMulVec (fun p : A × A => if p.1 = p.2 then 1 else 0)
        (fun p : B × B => if p.1 = p.2 then 1 else 0) := by
  ext r c
  by_cases ha : r.1 = r.2 <;> by_cases hb : c.1 = c.2 <;>
    simp [realign, Matrix.vecMulVec, Matrix.one_apply, ha, hb]

end QatlibQuantumCircuits.NoisyApprox25
