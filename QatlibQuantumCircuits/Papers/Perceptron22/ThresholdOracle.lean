module

public import Mathlib.Data.ZMod.Basic

/-! # Compute, threshold phase, and uncompute for the perceptron oracle

Pronin and Ostroukh, arXiv:2209.09496v1, algorithm steps 1–4, Eqs. (1)–(2)
and Figure 1.1. The phase bit represents a sign on the basis amplitude.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Perceptron22

/-- The two hidden activations and linear output in the source's example topology. -/
def output {R : Type*} [Semiring R] (i : Fin 4 → R) (w : Fin 6 → R) : R :=
  (i 0 * w 0 + i 1 * w 1) * w 4 + (i 2 * w 2 + i 3 * w 3) * w 5

/-- Add the forward-pass output to a work register, apply the conditional sign,
then subtract the forward-pass output to uncompute the register. -/
def thresholdOracle {R : Type*} [Ring R] [LE R] [DecidableLE R]
    (i : Fin 4 → R) (w : Fin 6 → R) (threshold : R) (state : R × ZMod 2) :
    R × ZMod 2 :=
  let computed := state.1 + output i w
  let phase := state.2 + if threshold ≤ computed then 1 else 0
  (computed - output i w, phase)

/-- The work register is restored and an initially clean register gives exactly the
threshold-controlled phase for the source topology. -/
theorem oracle_clean {R : Type*} [Ring R] [LE R] [DecidableLE R]
    (i : Fin 4 → R) (w : Fin 6 → R) (threshold : R) (phase : ZMod 2) :
    thresholdOracle i w threshold (0, phase) =
      (0, phase + if threshold ≤ output i w then 1 else 0) := by
  simp [thresholdOracle]

end QatlibQuantumCircuits.Perceptron22
