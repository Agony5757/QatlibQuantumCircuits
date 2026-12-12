module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-! # Ring closure for single-qubit Clifford+T synthesis

Kliuchnikov, Maslov and Mosca, arXiv:1206.5236v4, §2, Theorem 1
and the gate matrices in its forward direction.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactSingle12

/-- Generators used in the single-qubit word, including the phase gate and Pauli X. -/
inductive Gate where
  | hadamard
  | phase
  | piOverFour
  | bitFlip

/-- Evaluate the displayed 2 × 2 generator matrices. For the complex realization,
`a` is (1/√2), `i` is the imaginary unit, and `a * (1 + i)` is the T phase. -/
def gateMatrix {R : Type*} [Ring R] (a i : R) : Gate → Matrix (Fin 2) (Fin 2) R
  | .hadamard => !![a, a; a, -a]
  | .phase => !![1, 0; 0, i]
  | .piOverFour => !![1, 0; 0, a * (1 + i)]
  | .bitFlip => !![0, 1; 1, 0]

private theorem generator_entry {R : Type*} [Ring R] (S : Subring R)
    {a i : R} (ha : a ∈ S) (hi : i ∈ S) (g : Gate) (r c : Fin 2) :
    gateMatrix a i g r c ∈ S := by
  cases g <;> fin_cases r <;> fin_cases c <;>
    simp [gateMatrix, ha, hi, S.mul_mem ha (S.add_mem S.one_mem hi)]

/-- A finite product of generator matrices takes entries in every subring containing
(1/√2) and the imaginary unit, including their generated subring in the complex realization. -/
theorem word_entries {R : Type*} [Ring R] (S : Subring R) {a i : R}
    (ha : a ∈ S) (hi : i ∈ S) (word : List Gate) (r c : Fin 2) :
    ((word.map (gateMatrix a i)).prod : Matrix (Fin 2) (Fin 2) R) r c ∈ S := by
  induction word generalizing r c with
  | nil =>
    by_cases h : r = c <;> simp [h]
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact S.sum_mem fun j _ => S.mul_mem (generator_entry S ha hi g r j) (ih j c)

end QatlibQuantumCircuits.ExactSingle12
