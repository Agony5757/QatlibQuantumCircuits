module

import QatlibQuantumCircuits.Papers.SpinOrbit20.BitFlipChannel

set_option autoImplicit false
set_option warningAsError true

open Matrix
open QatlibQuantumCircuits

-- The optical parameter is the flip probability. The upstream parameter is the identity weight.
example (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    SpinOrbit20.bitFlip p ρ =
      Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger.bitFlip (1 - p) ρ := rfl

example (p : ℝ) :
    Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger.bitFlip (1 - p) (diagonal ![1, 0]) =
      diagonal ![1 - (p : ℂ), (p : ℂ)] :=
  SpinOrbit20.bitFlip_basis_zero p

example (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger.bitFlip (1 - p) ρ) = trace ρ :=
  SpinOrbit20.bitFlip_trace p ρ
