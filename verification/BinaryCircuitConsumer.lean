module

import QatlibQuantumCircuits.Concepts.BinaryCircuit.Execution

/-! Check the shared translator without any paper-level import. -/

open QatlibQuantumCircuits.BinaryCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateKit
open Qatlib.Concepts.WalkSearch.FrameSpectral (cnotFold)
open scoped Matrix

namespace QatlibQuantumCircuits.Verification.BinaryWord

def left : Cnot (Fin 3) := ⟨0,1,by decide⟩
def right : Cnot (Fin 3) := ⟨1,2,by decide⟩
def seed : Reg 3 := fun i => decide (i = 0)

/-- Empty circuits also work on the empty register. -/
theorem empty (r : Reg 0) :
    Run 1 (compile []) (Ket r) = Ket r ∧ GateCount (compile ([] : List (Cnot (Fin 0)))) = 0 := by
  refine ⟨?_, (resources _).2.2.1⟩
  rw [execute, permute, encode_fold, decode_encode]
  rfl

/-- A cancellation leaves two paid gates in the unreduced word. -/
theorem square {n : ℕ} (g : Cnot (Fin n)) :
    Denote 1 (compile [g,g]) = Denote 1 (compile ([] : List (Cnot (Fin n)))) ∧
    twoQOf (gates [g,g]) = 2 ∧ GateCount (compile [g,g]) = 2 := by
  refine ⟨denote_eq ?_, (resources _).2.2.2, (resources _).2.2.1⟩
  simpa [circuitParity] using g.parity_sq

/-- The second gate reads the bit written by the first. -/
theorem forward :
    Run 1 (compile [left, right]) (Ket seed) = Ket (fun _ : Fin 3 => true) := by
  rw [execute, permute, encode_fold, decode_encode]
  exact congrArg Ket (funext (by decide : ∀ i, cnotFold (pairs [left, right]) seed i = true))

/-- Reversing the word gives a different value on the third wire. -/
theorem backward :
    Run 1 (compile [right, left]) (Ket seed) = Ket (fun i : Fin 3 => decide (i ≠ 2)) := by
  rw [execute, permute, encode_fold, decode_encode]
  exact congrArg Ket (funext (by decide :
    ∀ i, cnotFold (pairs [right, left]) seed i = decide (i ≠ 2)))

/-- The two ordered products do not commute. -/
theorem different :
    Denote 1 (compile [left,right]) ≠ Denote 1 (compile [right,left]) := by
  intro equal
  have out := forward
  rw [run_denote, equal, ← run_denote, backward] at out
  have value := congrFun out (fun _ => true)
  have ne : (fun _ : Fin 3 => true) ≠ (fun i : Fin 3 => decide (i ≠ 2)) := by
    intro h
    have bad := congrFun h 2
    exact Bool.noConfusion (show true = false from bad)
  unfold Qatlib.Foundations.PureStateMath.Ket at value
  rw [ite_eq_right ne, ite_eq_left rfl] at value
  exact zero_ne_one value

#print axioms empty
#print axioms square
#print axioms forward
#print axioms backward
#print axioms different
#print axioms execute_amplitudes
#print axioms denote_then
end QatlibQuantumCircuits.Verification.BinaryWord
