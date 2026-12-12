module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Entrywise semantics of decohered pure maps

Carette, Cojocaru and Vilmart, arXiv:2508.04296v1, Proposition 2.
Preparation and readout use computational basis states.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DecoheredZx25

open Matrix

/-- Inserting a computational basis projector and reading the output
diagonal gives the squared modulus of the corresponding matrix entry. -/
theorem decohered_pure_entry {X Y : Type*} [Fintype X] [DecidableEq X]
    (pureMap : Matrix Y X ℂ) (x : X) (y : Y) :
    (pureMap * Matrix.single x x (1 : ℂ) * pureMapᴴ) y y = (Complex.normSq (pureMap y x) : ℂ) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_eq_single x]
  · rw [Matrix.single_mul_apply_same, one_mul, Matrix.conjTranspose_apply,
      Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  · intro z outside
    rw [Matrix.single_mul_apply_of_ne (1 : ℂ) x x z y outside, mul_zero]

end QatlibQuantumCircuits.DecoheredZx25
