module

import QatlibQuantumCircuits.Concepts.BinaryCircuit.Execution
import QatlibQuantumCircuits.Papers.Quantify20.CancelAdjacentCnot

/-! Cancellation preserves the compiled operator and saves two physical CNOTs. -/

open QatlibQuantumCircuits.BinaryCircuit
open QatlibQuantumCircuits.Quantify20
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateKit
open Qatlib.Concepts.CircuitLang.QueryWords

namespace QatlibQuantumCircuits.Verification.Cnot
variable {n : ℕ}

theorem remove_pair (g : Cnot (Fin n)) (u v : List (Cnot (Fin n))) :
    Denote 1 (compile (u ++ [g,g] ++ v)) = Denote 1 (compile (u ++ v)) ∧
    twoQOf (gates (u ++ [g,g] ++ v)) = twoQOf (gates (u ++ v)) + 2 := by
  refine ⟨denote_eq (cancel_adjacent_cnot g u v), ?_⟩
  rw [(resources _).2.2.2, (resources _).2.2.2, cancel_adjacent_cnot_count]

#print axioms remove_pair
end QatlibQuantumCircuits.Verification.Cnot
