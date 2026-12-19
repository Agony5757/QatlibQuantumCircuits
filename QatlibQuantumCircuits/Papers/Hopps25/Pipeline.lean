module

public import QatlibQuantumCircuits.Papers.Hopps25.Figure
public import QatlibQuantumCircuits.Papers.Hopps25.Layer

/-!
# Reassembly of the six-wire example of Figure 3

The two diagrams omit angle labels. Numbers below pair each output
rotation with the input occurrence having the same parity. In block 2
this places the last of the three rotations first.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Pipeline

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

abbrev Q := Fin 6
abbrev H := Fin 9
abbrev W := Word Q H

def a : Cnot Q := ⟨4,5,by decide⟩
def b : Cnot Q := ⟨3,4,by decide⟩
def c : Cnot Q := ⟨1,3,by decide⟩
def d : Cnot Q := ⟨0,1,by decide⟩
def e : Cnot Q := ⟨1,2,by decide⟩
def rev := @GraphCnot23.dual Q

def left : W :=
  [.cx a,.hole 5 0,.cx a,.cx b,.hole 4 1,.cx b,.cx a,.cx (rev a),.cx a,
    .cx b,.hole 4 2,.cx b]
def left' : W := [.cx a,.hole 5 0,.cx b,.hole 4 1,.cx (rev a),.hole 4 2,.cx b,.cx a]

def middle : W := [.cx c,.hole 3 3,.cx c,.cx d,.cx (rev d),.cx d,
    .cx c,.hole 3 4,.cx c,.cx d,.hole 1 5,.cx d]
def middle' : W := [.cx (rev d),.hole 0 5,.cx (rev c),.hole 1 3,
    .cx d,.hole 1 4,.cx (rev c),.cx (rev d)]

def tail : W := [.cx e,.cx (rev e),.cx e,.cx c,.hole 3 6,.cx c,
    .cx d,.hole 1 7,.cx d,.cx (rev e),.hole 1 8,.cx (rev e)]

def input := left ++ middle ++ tail
def output := left' ++ middle' ++ tail

def topology := SimpleGraph.fromRel (fun i j => (i,j) ∈ [a,b,c,d,e].map ends)
def job : Job Q H := ⟨topology,1,circuitParity (cnotList input), records input 1⟩

theorem orders :
    names input = [0,1,2,3,4,5,6,7,8] ∧ names output = [0,1,2,5,3,4,6,7,8] :=
  by decide +kernel

theorem matched : (records output 1).Perm (records input 1) := by
  rw [← Figure.trace_eq,← Figure.trace_eq]
  decide +kernel

theorem end_match : circuitParity (cnotList output) = circuitParity (cnotList input) := by
  have he : Check.rows 1 (cnotList output) = Check.rows 1 (cnotList input) := by decide +kernel
  simpa only [Check.rows_eq,mul_one] using he

theorem adjacent : ∀ g ∈ cnotList (input ++ output), topology.Adj g.control g.target := by
  change ∀ g ∈ cnotList (input ++ output), g.control ≠ g.target ∧
    ((g.control,g.target) ∈ [a,b,c,d,e].map ends ∨ (g.target,g.control) ∈ [a,b,c,d,e].map ends)
  decide +kernel

theorem realizes : job.Realizes input ∧ job.Realizes output := by
  have h := adjacent
  rw [cnotList_append,List.forall_mem_append] at h
  exact ⟨⟨h.1,mul_one _,List.Perm.refl _⟩,⟨h.2,(mul_one _).trans end_match,matched⟩⟩

theorem substitute_blocks (δ θ : H → ℝ) (ψ : QState (Reg 6)) :
    Run 1 (program input δ θ) ψ = Run 1 (program output δ θ) ψ :=
  substitute realizes.1 realizes.2 rfl δ θ ψ

theorem pipeline_cost (δ θ : H → ℝ) :
    (cnotList input).length = 27 ∧ (cnotList output).length = 19 ∧
    GateCount (program input δ θ) = 36 ∧ GateCount (program output δ θ) = 28 := by
  rw [(realizes.1.cost δ θ).2.2,(realizes.2.cost δ θ).2.2]
  rw [show job.terms = Figure.trace input 1 from (Figure.trace_eq ..).symm]
  decide +kernel

end QatlibQuantumCircuits.Hopps25.Pipeline
