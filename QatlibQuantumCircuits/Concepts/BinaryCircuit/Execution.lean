module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Gates.GateKit.Cor74Counts
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Concepts.Search.Walks.WalkSearch.FrameSpectral.WalkAccessConstructionCircuitLemmas

/-!
# From binary elimination to executable CNOT words

The list is in time order. The first gate acts rightmost on a column vector.
Forward action on a basis label and inverse action on amplitudes therefore use
opposite list orders. All counts refer to the same unsimplified word.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateKit
open Qatlib.Concepts.WalkSearch.FrameSpectral (cnotFold run_cnot_block)

namespace QatlibQuantumCircuits.BinaryCircuit

variable {n : ℕ}

/-- Label the vertices of a finite architecture, retaining the control and target order. -/
def Cnot.number {V : Type*} (e : V ≃ Fin n) (g : Cnot V) : Cnot (Fin n) :=
  ⟨e g.control, e g.target, e.injective.ne g.distinct⟩

/-- The scalar encoding of a Boolean wire. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Binary vector addition is XOR on the Boolean register. -/
theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

/-- View a basis label as a binary column. -/
def encode (r : Reg n) : Fin n → ZMod 2 := bit ∘ r

/-- Recover a basis label from a binary column. -/
def decode (x : Fin n → ZMod 2) : Reg n := fun i => decide (x i = 1)

/-- All Boolean labels survive conversion to binary columns. -/
@[simp] theorem decode_encode (r : Reg n) : decode (encode r) = r := by
  funext i
  change decide (bit (r i) = 1) = r i
  cases r i <;> decide

/-- Every binary column is represented, including at zero width. -/
@[simp] theorem encode_decode (x : Fin n → ZMod 2) : encode (decode x) = x := by
  have h : ∀ a : ZMod 2, bit (decide (a = 1)) = a := by decide
  exact funext fun i => h (x i)

/-- Control and target pairs in time order. -/
def pairs (gs : List (Cnot (Fin n))) : List (Fin n × Fin n) :=
  gs.map fun g => (g.control, g.target)

/-- Each binary instruction gives one two-wire gate. -/
def gates (gs : List (Cnot (Fin n))) : List (ReflectionGate n) := (pairs gs).map Sum.inr

/-- Execute the original word with the public circuit semantics. -/
noncomputable def compile (gs : List (Cnot (Fin n))) : Circuit (Reg n) :=
  reflectionCompile (gates gs)

/-- No pair can alias its two endpoints. -/
theorem legal_pairs (gs : List (Cnot (Fin n))) : ∀ p ∈ pairs gs, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
  exact g.distinct

/-- Every gate in the translated program satisfies its support condition. -/
theorem legal (gs : List (Cnot (Fin n))) : reflectionLegal (gates gs) := by
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  exact legal_pairs gs p hp

/-- Compile without oracles or ancillas and charge one explicit two-wire gate per instruction. -/
theorem resources (gs : List (Cnot (Fin n))) :
    IsUnitaryCircuit (compile gs) ∧ QueryCount (compile gs) = 0 ∧
    GateCount (compile gs) = gs.length ∧ twoQOf (gates gs) = gs.length := by
  obtain ⟨hu, hq, hc⟩ := local_reflection_gate_support_unitarity_counts n (gates gs) (legal gs)
  refine ⟨hu, hq, hc.trans (by simp [gates, pairs]), ?_⟩
  clear hu hq hc
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change twoQOf (gates gs) + 1 = gs.length + 1
    rw [ih]

/-- The public walk construction and the elimination matrix implement the same bit update. -/
theorem encode_fold (gs : List (Cnot (Fin n))) (r : Reg n) :
    circuitParity gs *ᵥ encode r = encode (cnotFold (pairs gs) r) := by
  unfold encode
  induction gs generalizing r with
  | nil => simp [circuitParity, pairs, cnotFold]
  | cons g gs ih =>
    have single : circuitParity [g] = g.parity := by simp [circuitParity]
    have step : Function.update (bit ∘ r) g.target ((bit ∘ r) g.target + (bit ∘ r) g.control) =
        bit ∘ Function.update r g.target (r g.target ^^ r g.control) := by
      funext i
      by_cases hi : i = g.target
      · subst i
        simp [bit_xor]
      · simp [hi]
    rw [show g :: gs = [g] ++ gs from rfl, circuitParity_append, single,
      ← Matrix.mulVec_mulVec, Cnot.parity_mulVec, step]
    exact ih _

/-- Forward permutation of computational labels. -/
def permute (gs : List (Cnot (Fin n))) (r : Reg n) : Reg n :=
  decode (circuitParity gs *ᵥ encode r)

/-- Reversing the gate word computes the preimage of a basis label. -/
theorem reverse_permute (gs : List (Cnot (Fin n))) (r : Reg n) :
    permute gs.reverse (permute gs r) = r := by
  unfold permute
  rw [encode_decode, Matrix.mulVec_mulVec, circuitParity_rev_mul, Matrix.one_mulVec, decode_encode]

/-- Basis-state semantics of an arbitrary CNOT list in the original execution order. -/
theorem execute (gs : List (Cnot (Fin n))) (r : Reg n) :
    Run 1 (compile gs) (Ket r) = Ket (permute gs r) := by
  rw [permute, encode_fold, decode_encode]
  simpa only [compile, gates, reflectionCompile, List.map_map, Function.comp_def, reflectionGateMatrix]
    using run_cnot_block (pairs gs) r (legal_pairs gs)

/-- Matrix entries are the computational-basis permutation entries. -/
theorem entry (gs : List (Cnot (Fin n))) (i j : Reg n) :
    Denote 1 (compile gs) i j = if i = permute gs j then 1 else 0 := by
  rw [← applyGate_eq_mulVec_ket (Denote 1 (compile gs)) j i, ← run_denote, execute]
  rfl

/-- All complex amplitudes transform by inverse image, including unnormalised states. -/
theorem execute_amplitudes (gs : List (Cnot (Fin n))) (ψ : QState (Reg n)) (i : Reg n) :
    Run 1 (compile gs) ψ i = ψ (permute gs.reverse i) := by
  rw [run_denote]
  simp only [ApplyGate, Matrix.mulVec, dotProduct, entry]
  rw [Finset.sum_eq_single (permute gs.reverse i)]
  · have hi := reverse_permute gs.reverse i
    rw [List.reverse_reverse] at hi
    rw [hi, ite_eq_left rfl, one_mul]
  · intro j _ h
    have ne : i ≠ permute gs j := by
      intro e
      apply h
      rw [e, reverse_permute]
    rw [ite_eq_right ne, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Equal binary matrices suffice for equality of the complete complex operators. -/
theorem denote_eq {gs hs : List (Cnot (Fin n))} (same : circuitParity gs = circuitParity hs) :
    Denote 1 (compile gs) = Denote 1 (compile hs) := by
  ext i j
  rw [entry, entry, permute, permute, same]

/-- Composition of the translated words preserves the reversed matrix product. -/
theorem denote_then (gs hs : List (Cnot (Fin n))) :
    Denote 1 (compile (gs ++ hs)) = Denote 1 (compile hs) * Denote 1 (compile gs) := by
  have append : compile (gs ++ hs) = compile gs ++ compile hs := by
    simp only [compile, gates, pairs, List.map_append, reflectionCompile_append]
  rw [append, denote_append]

end QatlibQuantumCircuits.BinaryCircuit
