module

public import QatlibQuantumCircuits.Papers.CnotHoles23.OrderedPlugging
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Execution

/-!
# Replace compiled CNOT blocks between ordered holes

Based on arXiv:2308.16496v1, Sections 2 and 3. The order and identity of
holes are fixed. A plug need not be unitary for the equality below.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open QatlibQuantumCircuits.BinaryCircuit

namespace QatlibQuantumCircuits.CnotHoles23

variable {n : ℕ} {H : Type*}

/-- Read the output of a compiled word on the binary labelling of a register. -/
noncomputable def compiledBlock (gs : List (Cnot (Fin n))) (ψ : Amplitudes (Fin n)) :
    Amplitudes (Fin n) :=
  fun x => Run 1 (compile gs) (fun r => ψ (encode r)) (decode x)

/-- Inverse-image semantics follows from the public circuit action on every amplitude. -/
theorem compiled_block_eq (gs : List (Cnot (Fin n))) : compiledBlock gs = blockAction gs := by
  funext ψ x
  unfold compiledBlock blockAction
  rw [execute_amplitudes, permute, encode_decode, encode_decode]

/-- Interleave the actual circuit interpreter with the operations chosen for the holes. -/
noncomputable def runPlug (p : H → Amplitudes (Fin n) → Amplitudes (Fin n)) :
    OrderedComb (Fin n) H → Amplitudes (Fin n) → Amplitudes (Fin n)
  | [], ψ => ψ
  | .inl gs :: rest, ψ => runPlug p rest (compiledBlock gs ψ)
  | .inr h :: rest, ψ => runPlug p rest (p h ψ)

/-- Evaluation with compiled blocks agrees with the abstract ordered comb. -/
theorem runPlug_eq (p : H → Amplitudes (Fin n) → Amplitudes (Fin n))
    (xs : OrderedComb (Fin n) H) : runPlug p xs = plug p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext ψ
    cases x <;> simp only [runPlug, plug, compiled_block_eq, ih]

/-- Local parity replacements preserve the action on arbitrary input amplitudes. -/
theorem replace_compiled {xs ys : OrderedComb (Fin n) H} (same : List.Forall₂ SameEntry xs ys)
    (p : H → Amplitudes (Fin n) → Amplitudes (Fin n)) : runPlug p xs = runPlug p ys := by
  rw [runPlug_eq, runPlug_eq, plug_eq same p]

end QatlibQuantumCircuits.CnotHoles23
