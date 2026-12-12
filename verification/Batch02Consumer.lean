module

import QatlibQuantumCircuits.Papers.DiffuseSynth25.Infidelity
import QatlibQuantumCircuits.Papers.LinearCnot03.Counting
import QatlibQuantumCircuits.Papers.ModelCount25.CyclicTrace
import QatlibQuantumCircuits.Papers.ParityNet21.RowCost
import QatlibQuantumCircuits.Papers.RoutedPhase20.GadgetConjugation
import QatlibQuantumCircuits.Papers.TokenCnot20.OutputMapping
import QatlibQuantumCircuits.Papers.WelchDiag14.IntervalEntangler
import QatlibQuantumCircuits.Papers.XySynthesis23.EnergyBlocks

open QatlibQuantumCircuits
open scoped BigOperators Matrix

private def gate : BinaryCircuit.Cnot (Fin 2) :=
  ⟨0, 1, by decide⟩

example : BinaryCircuit.circuitParity [gate].reverse = gate.parity :=
  LinearCnot03.synthesize_reverse [gate] gate.parity (by
    simpa [BinaryCircuit.circuitParity] using gate.parity_sq)

example (M : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (h : BinaryCircuit.circuitParity [gate] * Mᵀ = 1) :
    (BinaryCircuit.circuitParity [gate].reverse)ᵀ = M := by
  simpa using TokenCnot20.transpose_reduction [gate] M 1 (by simp) (by simpa using h)

example (x : Fin 2 → ZMod 2) :
    (fun _ : Fin 2 => (1 : ZMod 2)) ⬝ᵥ (gate.parity *ᵥ x) =
      (Function.update (fun _ : Fin 2 => (1 : ZMod 2)) 0 0) ⬝ᵥ x := by
  have cancel : (1 : ZMod 2) + 1 = 0 := by decide
  simpa [gate, cancel] using RoutedPhase20.commute_gadget gate (fun _ => 1) x

private def rowWeight (r : Fin 2 → ZMod 2) : ℤ :=
  ∑ j, if r j = 1 then 1 else 0

example (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (∑ i, rowWeight ((gate.parity * A) i)) =
      (∑ i, rowWeight (A i)) + (rowWeight (A 1 + A 0) - rowWeight (A 1)) :=
  ParityNet21.weight_delta rowWeight A gate

example (state : Fin 8 × ZMod 2) :
    WelchDiag14.entangle 1 3 (WelchDiag14.entangle 3 6 state) =
      WelchDiag14.entangle 1 6 state :=
  WelchDiag14.entangle_adjacent (by decide) (by decide) state

example (U : Matrix (Fin 3) (Fin 3) ℂ)
    (h : XySynthesis23.numberOp Fin.val * U = U * XySynthesis23.numberOp Fin.val) :
    U 0 2 = 0 :=
  (XySynthesis23.commute_iff_blocks Fin.val U).mp h 0 2 (by decide)

example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ModelCount25.closedWeight A 1 = Matrix.trace A :=
  ModelCount25.identity_closure A

example (phase : ℂ) (h : Complex.normSq phase = 1) :
    DiffuseSynth25.infidelity (phase • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  rw [DiffuseSynth25.infidelity_phase _ _ h, DiffuseSynth25.infidelity_one]
