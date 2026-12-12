module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Projection fingerprints respect global phase

Trinh et al., arXiv:2601.22372v1, §2. Conjugation gives the action of
a circuit on a density matrix or a local projection.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Manjushri26

open Matrix

/-- The conjugated matrix used as a projection fingerprint. -/
def fingerprint {Q : Type*} [Fintype Q]
    (circuit projection : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  circuit * projection * circuitᴴ

/-- Multiplication of the entire circuit by a unit phase leaves every
projection fingerprint unchanged. -/
theorem fingerprint_mul_phase {Q : Type*} [Fintype Q]
    (circuit projection : Matrix Q Q ℂ) (phase : ℂ) (unit : Complex.normSq phase = 1) :
    fingerprint (phase • circuit) projection = fingerprint circuit projection := by
  have castUnit : (Complex.normSq phase : ℂ) = 1 := by exact_mod_cast unit
  rw [Complex.normSq_eq_conj_mul_self, mul_comm] at castUnit
  change phase * star phase = 1 at castUnit
  rw [fingerprint, fingerprint, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, castUnit, one_smul]

/-- If the circuit has an adjoint inverse then conjugating a projection
produces another idempotent projection matrix. -/
theorem fingerprint_idempotent {Q : Type*} [Fintype Q] [DecidableEq Q]
    (circuit projection : Matrix Q Q ℂ) (inverse : circuitᴴ * circuit = 1)
    (idempotent : projection * projection = projection) :
    fingerprint circuit projection * fingerprint circuit projection = fingerprint circuit projection := by
  unfold fingerprint
  calc
    _ = circuit * (projection * (circuitᴴ * circuit) * projection) * circuitᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [inverse, Matrix.mul_one, idempotent]

/-- Conjugating a self-adjoint projection has a self-adjoint fingerprint. -/
theorem fingerprint_self_adjoint {Q : Type*} [Fintype Q]
    (circuit projection : Matrix Q Q ℂ) (selfAdjoint : projectionᴴ = projection) :
    (fingerprint circuit projection)ᴴ = fingerprint circuit projection := by
  simp only [fingerprint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    selfAdjoint, Matrix.mul_assoc]

end QatlibQuantumCircuits.Manjushri26
