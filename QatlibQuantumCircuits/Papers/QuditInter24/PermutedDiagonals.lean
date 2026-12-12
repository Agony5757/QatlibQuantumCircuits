module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Equiv.Basic

/-! # Permuting diagonal phases in a qudit gate representation

Amaro-Alcalá, Sanders and de Guise, arXiv:2407.14963v2, Eqs. (III.3)–(III.5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.QuditInter24

/-- A diagonal gate followed algebraically by the pullback of a basis permutation. -/
def phasedPermutation {V R : Type*} [Mul R] (phase : V → R) (motion : V ≃ V)
    (a : V → R) (i : V) : R :=
  phase i * a (motion.symm i)

/-- Composing two permuted diagonal maps permutes the interior diagonal
entries and multiplies the corresponding phases pointwise. -/
theorem phased_permutation_comp {V R : Type*} [Semigroup R]
    (p q : V → R) (σ τ : V ≃ V) (a : V → R) :
    phasedPermutation p σ (phasedPermutation q τ a) =
      phasedPermutation (fun i => p i * q (σ.symm i)) (τ.trans σ) a := by
  funext i
  simp [phasedPermutation, mul_assoc]

/-- Conjugation by the permutation alone places each diagonal entry at
the permuted basis index. -/
theorem permute_diagonal {V R : Type*} [Monoid R] (p a : V → R) (σ : V ≃ V) :
    phasedPermutation (fun _ => 1) σ
      (phasedPermutation p (Equiv.refl V) (phasedPermutation (fun _ => 1) σ.symm a)) =
        fun i => p (σ.symm i) * a i := by
  funext i
  simp [phasedPermutation]

end QatlibQuantumCircuits.QuditInter24
