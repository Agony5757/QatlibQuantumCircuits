module

import QatlibQuantumCircuits.Concepts.WirePermutation.Involutions

open Qatlib.Concepts.CircuitLang.WirePerm
open QatlibQuantumCircuits.Concepts.WirePermutation

example : WirePermGate wireSwap2 * WirePermGate wireSwap2 = 1 :=
  wire_permutation_square_eq_one wireSwap2 wireSwap2_symm
