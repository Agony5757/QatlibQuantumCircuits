module

public import Mathlib.Analysis.Complex.Basic
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-!
# Parity-preserving replacement in an ordered comb

Murphy and Kissinger, arXiv:2308.16496v1, §§2.1 and 2.3, Definition 2.1 and Algorithm 2.
Here the legal order and common logical-wire labels are fixed before inserting gates.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit
open scoped Matrix

variable {V H : Type*} [Fintype V] [DecidableEq V]

/-- Complex amplitudes indexed by binary computational-basis labels. -/
abbrev Amplitudes (V : Type*) := (V → ZMod 2) → ℂ

/-- An ordered comb contains CNOT blocks interleaved with named holes. -/
abbrev OrderedComb (V H : Type*) := List (List (Cnot V) ⊕ H)

/-- Apply the basis permutation of a CNOT block by taking preimages using the reversed word. -/
def blockAction (gs : List (Cnot V)) (ψ : Amplitudes V) : Amplitudes V :=
  fun y => ψ (circuitParity gs.reverse *ᵥ y)

/-- Evaluate an ordered comb after giving each hole its operation on register amplitudes. -/
def plug (p : H → Amplitudes V → Amplitudes V) :
    OrderedComb V H → Amplitudes V → Amplitudes V
  | [], ψ => ψ
  | Sum.inl gs :: rest, ψ => plug p rest (blockAction gs ψ)
  | Sum.inr h :: rest, ψ => plug p rest (p h ψ)

/-- Two entries agree if they have the same parity or refer to the same hole. -/
def SameEntry : (List (Cnot V) ⊕ H) → (List (Cnot V) ⊕ H) → Prop
  | .inl gs, .inl hs => circuitParity gs = circuitParity hs
  | .inr h, .inr k => h = k
  | _, _ => False

/-- A common parity matrix implies a common action on every complex amplitude vector. -/
theorem blockAction_eq {gs hs : List (Cnot V)}
    (h : circuitParity gs = circuitParity hs) : blockAction gs = blockAction hs := by
  have hrev : circuitParity gs.reverse = circuitParity hs.reverse := by
    calc
      circuitParity gs.reverse = circuitParity gs.reverse * (circuitParity hs * circuitParity hs.reverse) := by
        have hinv := circuitParity_rev_mul hs.reverse
        simp only [List.reverse_reverse] at hinv
        rw [hinv, mul_one]
      _ = circuitParity hs.reverse := by rw [← h, ← mul_assoc, circuitParity_rev_mul, one_mul]
  unfold blockAction
  rw [hrev]

/-- Replacing any ordered comb blocks by equal-parity blocks preserves the complete plugged
action, for every plugging map and every register amplitude vector. -/
theorem plug_eq {xs ys : OrderedComb V H} (same : List.Forall₂ SameEntry xs ys)
    (p : H → Amplitudes V → Amplitudes V) : plug p xs = plug p ys := by
  induction same with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    funext ψ
    cases x with
    | inl gs =>
      cases y with
      | inl hs => rw [plug, plug, blockAction_eq h, ih]
      | inr k => exact False.elim h
    | inr j =>
      cases y with
      | inl hs => exact False.elim h
      | inr k =>
        change j = k at h
        subst k
        rw [plug, plug, ih]

/-- Renaming the holes along a bijection leaves the plugged action unchanged when their
operations are transported along the same bijection. -/
theorem plug_rename {K : Type*} (e : H ≃ K) (xs : OrderedComb V H)
    (p : H → Amplitudes V → Amplitudes V) :
    plug (fun k => p (e.symm k)) (xs.map (Sum.map id e)) = plug p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext ψ
    cases x with
    | inl gs => simp only [List.map_cons, Sum.map_inl, id_eq, plug, ih]
    | inr h => simp only [List.map_cons, Sum.map_inr, plug, e.symm_apply_apply, ih]

/-- CNOTs that do not write to each other's controls can be reordered without changing their
combined parity, in particular when their wire supports are disjoint. -/
theorem reorder_cnot (g h : Cnot V) (cross₁ : g.control ≠ h.target)
    (cross₂ : h.control ≠ g.target) : g.parity * h.parity = h.parity * g.parity := by
  simp [Cnot.parity, Matrix.transvection, Matrix.add_mul, Matrix.mul_add, cross₁, cross₂,
    add_comm, add_left_comm]

end QatlibQuantumCircuits.CnotHoles23
