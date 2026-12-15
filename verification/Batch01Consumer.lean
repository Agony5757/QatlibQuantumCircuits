module

import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
import QatlibQuantumCircuits.Papers.ApproxDiag24.PhaseOmission
import QatlibQuantumCircuits.Papers.CnotHoles23.CompiledPlugging
import QatlibQuantumCircuits.Papers.DepthOpt12.MeetInMiddle
import QatlibQuantumCircuits.Papers.ExactCT14.HadamardReduction
import QatlibQuantumCircuits.Papers.GraphCnot23.CompiledEdge
import QatlibQuantumCircuits.Papers.GreedyCnot22.CompiledReverse
import QatlibQuantumCircuits.Papers.Hopps25.PhaseExtraction

open QatlibQuantumCircuits
open QatlibQuantumCircuits.BinaryCircuit
open scoped BigOperators Matrix

/-- There is a removable qubit other than the reserved qubit in a connected three-wire device. -/
example {G : SimpleGraph (Fin 3)} (hG : G.Connected) (reserved : Fin 3) :
    ∃ i, i ≠ reserved ∧ (G.induce ({i}ᶜ : Set (Fin 3))).Connected := by
  obtain ⟨i, j, hij, hi, hj⟩ := GraphCnot23.two_key_qubits hG
  by_cases heq : i = reserved
  · exact ⟨j, heq ▸ hij.symm, hj⟩
  · exact ⟨i, heq, hi⟩

example {G : SimpleGraph (Fin 2)} (edge : G.Adj 0 1) (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (Cnot.parity ⟨0, 1, edge.ne⟩) * A = A.updateRow 1 (A 1 + A 0) :=
  (GraphCnot23.edge_cnot_elimination edge A).1

example (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : ∀ i j, i < j → A i j = 0)
    (diag : ∀ i, A i i = 1) (hbit : A 2 0 = 1) :
    ((Cnot.parity (⟨0, 2, by decide⟩ : Cnot (Fin 3))) * A) 2 0 = 0 :=
  (GreedyCnot22.greedy_step A (i := 0) (j := 2) (by decide) h diag).2.2
    0 ((diag 0).trans hbit.symm)

example (g : Cnot (Fin 2)) :
    circuitParity [g].reverse = g.parity := by
  apply GreedyCnot22.reverse_synthesizes
  simpa [circuitParity] using g.parity_sq

example (k : ℕ) : (∑ j ∈ Finset.range k, (j + 2) * 2 ^ (k - 1 - j)) ≤ 3 * 2 ^ k :=
  le_of_add_le_left (GreedyCnot22.distinct_prefix_bound k).le

example {R : Type} [CommRing R] {w b c : R} (hw : w ^ 4 = -1) :
    ∃ x y : R, (1 + w) ∣ x ∧ (1 + w) ∣ y ∧
      (w - w ^ 3) * x = b + (1 + w) ^ 3 * c + b ∧
      (w - w ^ 3) * y = (b + (1 + w) ^ 3 * c) - b :=
  ExactCT14.hadamard_reduction hw (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)

example {G : Type} [Group G] {layers : Set G}
    (closed : ∀ x ∈ layers, x⁻¹ ∈ layers) (x y : G) (hx : x ∈ layers) (hy : y ∈ layers) :
    (((fun V => V * (x * y)) '' DepthOpt12.depthSet layers 1) ∩
      DepthOpt12.depthSet layers 1).Nonempty := by
  apply (DepthOpt12.balanced_iff closed 2 (x * y)).mp
  exact ⟨[x, y], rfl, by simp [hx, hy], by simp⟩

example (g : Cnot (Fin 2))
    (p : Unit → CnotHoles23.Amplitudes (Fin 2) → CnotHoles23.Amplitudes (Fin 2)) :
    CnotHoles23.plug p [.inl [g, g], .inr ()] = CnotHoles23.plug p [.inl [], .inr ()] := by
  apply CnotHoles23.plug_eq
  refine .cons ?_ (.cons rfl .nil)
  change circuitParity [g, g] = circuitParity []
  simpa [circuitParity] using g.parity_sq

example (g : Cnot (Fin 4)) (e : Bool ≃ Fin 2)
    (p : Bool → CnotHoles23.Amplitudes (Fin 4) → CnotHoles23.Amplitudes (Fin 4)) :
    CnotHoles23.plug (fun k => p (e.symm k)) [.inl [g], .inr (e true)] =
      CnotHoles23.plug p [.inl [g], .inr true] :=
  CnotHoles23.plug_rename e [.inl [g], .inr true] p

example (g h : Cnot (Fin 4)) (hg : g.control ≠ h.target) (hh : h.control ≠ g.target) :
    circuitParity [g, h] = circuitParity [h, g] := by
  simpa [circuitParity] using CnotHoles23.reorder_cnot h g hh hg

example (g : Cnot (Fin 2)) (θ : ℝ) (x : Fin 2 → ZMod 2) :
    Hopps25.run [.cnot g, .phase g.target θ] (x, 0) =
      (g.parity *ᵥ x, Hopps25.phaseBit θ ((g.parity *ᵥ x) g.target)) := by
  have h := Hopps25.extract_correct [.cnot g, .phase g.target θ] 1 x 0
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  have hrow : A.updateRow g.target (A g.target + A g.control) = g.parity := by
    rw [← g.parity_mul]
    exact mul_one _
  rw [Matrix.one_mulVec] at h
  simp only [Hopps25.extract] at h
  rw [show (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).updateRow g.target
      (A g.target + A g.control) = g.parity from hrow] at h
  simpa [Hopps25.evalTerms, Matrix.mulVec] using h

example {G : SimpleGraph (Fin 2)} {enabled : Fin 2 × Fin 2 → Bool}
    {A B : Matrix (Fin 2) (Fin 2) (ZMod 2)} (sat : Hopps25.SerialStep G enabled A B)
    (picked : enabled (0, 1) = true) : B = A.updateRow 1 (A 1 + A 0) := by
  obtain ⟨g, _, active, hg⟩ := Hopps25.decode_serial_step sat
  have pair := (active (0, 1)).mp picked
  have hc : g.control = 0 := (congrArg Prod.fst pair).symm
  have ht : g.target = 1 := (congrArg Prod.snd pair).symm
  rw [hg, Cnot.parity_mul, hc, ht]

example (z : ℂ) :
    ApproxDiag24.diagonalErrorSq (fun _ : Fin 2 => 1) (fun _ => z) =
      2 * (‖1 - z‖ / 2) ^ 2 := by
  simpa using ApproxDiag24.omit_one (Finset.univ : Finset (Fin 2)) (fun _ => 1)
    (fun _ => norm_one) z

example {z γ : ℂ} {ε : ℝ} (hz : ‖z‖ = 1) (hγ : ‖γ‖ ≤ 1) (hε : ‖z - γ‖ ≤ ε) :
    ‖z - γ‖ ^ 2 + (1 - ‖γ‖ ^ 2) ≤ ε ^ 2 + 2 * ε := by
  simpa using AncillaCT12.controlled_error (β := 1) hz hγ (by simp) hε

namespace QatlibQuantumCircuits.Verification.Batch01
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateKit
open Qatlib.Concepts.CircuitLang.QueryWords

/-- A graph-constrained first step and the rest of its elimination certificate determine a
single compiled circuit. Replacing a block with that parity also preserves any following hole. -/
theorem edge_reverse_plug {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (edge : G.Adj a b) (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (tail block : List (Cnot (Fin n)))
    (finish : circuitParity tail * A.updateRow b (A b + A a) = 1)
    (original : circuitParity block = A)
    (p : Unit → CnotHoles23.Amplitudes (Fin n) → CnotHoles23.Amplitudes (Fin n))
    (r : Reg n) :
    let g := GraphCnot23.edgeGate (Equiv.refl (Fin n)) edge
    let word := ([g] ++ tail).reverse
    Run 1 (compile word) (Ket r) = Ket (decode (A *ᵥ encode r)) ∧
    twoQOf (gates word) = tail.length + 1 ∧
    Denote 1 (compile word) = Denote 1 (compile block) ∧
    CnotHoles23.runPlug p [.inl word, .inr ()] = CnotHoles23.runPlug p [.inl block, .inr ()] := by
  let g := GraphCnot23.edgeGate (Equiv.refl (Fin n)) edge
  let gs := [g] ++ tail
  have hrow : circuitParity [g] * A = A.updateRow b (A b + A a) :=
    (GraphCnot23.edge_execution (Equiv.refl (Fin n)) edge A r).1
  have done : circuitParity gs * A = 1 := by
    unfold gs
    rw [circuitParity_append, mul_assoc, hrow, finish]
  have reversed := GreedyCnot22.execute_reverse gs A done
  have same : circuitParity gs.reverse = circuitParity block :=
    (GreedyCnot22.reverse_synthesizes gs A done).trans original.symm
  refine ⟨reversed.1 r, ?_, denote_eq same, CnotHoles23.replace_compiled ?_ p⟩
  · simpa only [gs, List.length_append, List.length_singleton, Nat.add_comm] using reversed.2.2.2.2
  · exact .cons same (.cons rfl .nil)

/-- Sharing a control or a target is sufficient for a permutation of the two instructions. -/
theorem swap_shared {n : ℕ} (g h : Cnot (Fin n))
    (shared : g.control = h.control ∨ g.target = h.target) :
    Denote 1 (compile [g,h]) = Denote 1 (compile [h,g]) := by
  have cross : g.control ≠ h.target ∧ h.control ≠ g.target := by
    rcases shared with c | t
    · exact ⟨c.symm ▸ h.distinct, c ▸ g.distinct⟩
    · exact ⟨t ▸ g.distinct, t.symm ▸ h.distinct⟩
  apply denote_eq
  simpa [circuitParity] using CnotHoles23.reorder_cnot h g cross.2 cross.1

#print axioms edge_reverse_plug
#print axioms swap_shared
#print axioms CnotHoles23.runPlug_eq
#print axioms GraphCnot23.edge_execution
#print axioms GreedyCnot22.execute_reverse
end QatlibQuantumCircuits.Verification.Batch01
