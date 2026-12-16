module

public import Qatlib.Concepts.Circuit.Words.CircuitLang.WirePerm

/-!
# WirePermutation

A small consumer-facing lemma for gate synthesis, wiring, and verified circuit transformations.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Concepts.WirePermutation

open Qatlib.Concepts.CircuitLang.WirePerm
open Qatlib.Concepts.CircuitLang.WireReg

/-- A wire permutation that is its own inverse acts involutively on the register. -/
theorem wire_permutation_square_eq_one {n : ℕ} (e : Wire n ≃ Wire n) (h : e.symm = e) :
    WirePermGate e * WirePermGate e = 1 := by
  simpa only [h] using permGate_symm e

end QatlibQuantumCircuits.Concepts.WirePermutation
