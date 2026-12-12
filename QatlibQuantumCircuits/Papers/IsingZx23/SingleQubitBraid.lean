module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QatlibQuantumCircuits.Papers.NearOptimal18.HadamardEuler

/-! # The single-qubit Yang–Baxter relation for the Ising phases

Ahmadi and Kissinger, arXiv:2211.03855v3, §VI.B, Eqs. (48) and (49).
-/

@[expose] public section

namespace QatlibQuantumCircuits.IsingZx23

open NearOptimal18
open scoped Matrix

/-- The two positive quarter-turn chains have exactly equal matrices. -/
theorem positive_quarter_turn_braid : phaseZ * phaseX * phaseZ = phaseX * phaseZ * phaseX := by
  rw [hadamard_euler_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseZ, phaseX, walsh, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> simp <;> ring

/-- Taking adjoints gives the negative quarter-turn chain used for the logical Ising braid. -/
theorem ising_yang_baxter :
    phaseZᴴ * phaseXᴴ * phaseZᴴ = phaseXᴴ * phaseZᴴ * phaseXᴴ := by
  have h := congrArg Matrix.conjTranspose positive_quarter_turn_braid
  simpa [Matrix.conjTranspose_mul, mul_assoc] using h

end QatlibQuantumCircuits.IsingZx23
