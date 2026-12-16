module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
public import Qatlib.Foundations.Information.Channels.ChannelTheory.BitFlip
import Mathlib.Tactic.Ring

/-! # The spin-orbit bit-flip model

The single-qubit channel experiment arXiv:2008.02631v2, §III.B, Eq. (24).
The mixture after summing the two Kraus contributions is used here.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SpinOrbit20

open Matrix

open Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger (flipGate)

/-- The optical parameter is the flip probability, the complement of
the no-flip probability in the common bit-flip channel. -/
def bitFlip (probability : ℝ) (state : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger.bitFlip (1 - probability) state

private theorem flipGate_self_adjoint : flipGateᴴ = flipGate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipGate, Matrix.conjTranspose_apply]

/-- Conjugation exchanges both indices, so the output populations are the
probability-weighted mixtures of the two input populations. -/
theorem bitFlip_apply (probability : ℝ) (state : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    bitFlip probability state i j =
      (1 - (probability : ℂ)) * state i j + (probability : ℂ) * state (1 - i) (1 - j) := by
  have exchanged : (flipGate * state * flipGate) i j = state (1 - i) (1 - j) := by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [flipGate]
  unfold bitFlip Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger.bitFlip
  rw [show 1 - (1 - probability) = probability by ring, flipGate_self_adjoint]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, exchanged]

/-- The bit-flip mixture preserves the trace. -/
theorem bitFlip_trace (probability : ℝ) (state : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (bitFlip probability state) = trace state := by
  simp only [trace, diag, Fin.sum_univ_two, bitFlip_apply]
  have swapZero : (1 : Fin 2) - 0 = 1 := by decide
  have swapOne : (1 : Fin 2) - 1 = 0 := by decide
  rw [swapZero, swapOne]
  ring

/-- A computational-basis input remains diagonal, with populations
equal to the no-flip and flip probabilities. -/
theorem bitFlip_basis_zero (probability : ℝ) :
    bitFlip probability (diagonal ![1, 0]) = diagonal ![1 - (probability : ℂ), (probability : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bitFlip_apply, Matrix.diagonal]

end QatlibQuantumCircuits.SpinOrbit20
