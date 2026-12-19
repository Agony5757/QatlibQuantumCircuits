module

public import QatlibQuantumCircuits.Papers.CnotHoles23.EveryTrace
import Mathlib.Tactic.FinCases

/-!
# Deleting an original wire can remove an essential routing vertex

The path 0—1—2 has a parity consisting only of 0 → 2. Row and column 1
are already isolated, so extractibility alone permits their deletion.
The two remaining wires have no edge and neither is isolated. The
non-cutting requirement of ordinary RowCol prevents this choice.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.CutVertex

open BinaryCircuit Matrix GraphCnot23 SimpleGraph Frontier

def line : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun x _ => x = 1)

theorem path_connected : line.Connected := by
  apply Connected.of_isUniversal (v:=1)
  intro i hi
  simp [line,fromRel,hi]

def bridge : Cnot (Fin 3) := ⟨0,2,by decide⟩
def input : Word (Fin 3) Empty := [.cx bridge]
def d := start input

theorem input_matrix : d.forward = extendRows 1 bridge.parity := by
  change circuitParity [address 1 bridge] = _
  simp [circuitParity,address_parity]

theorem center_clear :
    (1 : Fin 3) ∈ d.nodes ∧ OnEdges line d.nodes [] ∧
    Fixed (action d.labels [] * d.forward) (d.point 1) := by
  refine ⟨Finset.mem_univ _,by simp [OnEdges],?_⟩
  rw [action,show circuitParity ([] : List (Cnot (Fin 3))) = 1 from rfl,
    extend_one,one_mul,input_matrix]
  change Fixed _ (live (1 : Frame (Fin 3) Empty) 1)
  apply live_fixed
  constructor
  · funext j
    simp [bridge,Cnot.parity,Matrix.transvection]
  · intro j
    simp [bridge,Cnot.parity,Matrix.transvection]

def after := d.next 1 []

theorem remains : after.nodes = Finset.univ.erase 1 ∧ after.forward = d.forward := by
  refine ⟨rfl,?_⟩
  change action d.labels [] * d.forward = _
  rw [action,show circuitParity ([] : List (Cnot (Fin 3))) = 1 from rfl,
    extend_one,one_mul]

theorem no_edge (gs : List (Cnot (Fin 3))) (hg : OnEdges line after.nodes gs) : gs = [] := by
  by_contra hn
  obtain ⟨g,hg'⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨h₁,h₂,he⟩ := hg g hg'
  rw [remains.1] at h₁ h₂
  simp [line,fromRel,(Finset.mem_erase.mp h₁).1,(Finset.mem_erase.mp h₂).1] at he

theorem cross_entry : after.forward (.inl 2) (.inl 0) = 1 := by
  rw [remains.2,input_matrix]
  change bridge.parity 2 0 = 1
  simp [bridge,Cnot.parity,Matrix.transvection]

/-- No further active-row step exists under the induced active topology,
even if one drops the connectivity test on the next state. -/
theorem stuck :
    after.nodes.Nonempty ∧ after.forward ≠ 1 ∧
    ∀ i ∈ after.nodes, ∀ gs, OnEdges line after.nodes gs →
      ¬ Fixed (action after.labels gs * after.forward) (after.point i) := by
  refine ⟨⟨0,by rw [remains.1];decide⟩,?_,?_⟩
  · intro h
    have e := cross_entry
    rw [h,one_apply_ne (by decide)] at e
    exact zero_ne_one e
  · intro i hi gs hg
    rw [no_edge gs hg,action,show circuitParity ([] : List (Cnot (Fin 3))) = 1 from rfl,
      extend_one,one_mul]
    rw [remains.1] at hi
    intro hf
    change Fixed _ (Sum.inl i) at hf
    fin_cases i
    · have h := hf.2 (.inl 2)
      change after.forward (.inl 2) (.inl 0) = _ at h
      rw [cross_entry,one_apply_ne (by decide)] at h
      exact one_ne_zero h
    · exact (Finset.mem_erase.mp hi).1 rfl
    · have h := congrFun hf.1 (.inl 0)
      change after.forward (.inl 2) (.inl 0) = _ at h
      rw [cross_entry,one_apply_ne (by decide)] at h
      exact one_ne_zero h

end QatlibQuantumCircuits.CnotHoles23.CutVertex
