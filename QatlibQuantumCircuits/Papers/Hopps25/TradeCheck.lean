module

public import QatlibQuantumCircuits.Papers.Hopps25.SmallLayers

/-!
# Exclusion on a four-wire graph with a pendant edge

Wire 0 is adjacent only to 1. The remaining three wires form a triangle.
The requested output adds the parity of wires 0 and 1 to both 2 and 3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Trade

open BinaryCircuit CnotHoles23 Exclusion

abbrev Q := Fin 4

def a : Cnot Q := ⟨0,1,by decide⟩
def b : Cnot Q := ⟨1,2,by decide⟩
def c : Cnot Q := ⟨1,3,by decide⟩
def d : Cnot Q := ⟨2,3,by decide⟩
def edges := [a,b,c,d] ++ [a,b,c,d].map GraphCnot23.dual

def graph : SimpleGraph Q := SimpleGraph.fromRel (fun i j => (i,j) ∈ edges.map ends)

def goal := Check.rows 1 [a,b,c,a]
def job : Job Q Unit := ⟨graph,1,goal,[]⟩

theorem cover : Covers job.graph (candidates edges) := by
  apply covers_four (by decide)
  change ∀ i j : Q, (i ≠ j ∧ ((i,j) ∈ edges.map ends ∨ (j,i) ∈ edges.map ends)) →
    (i,j) ∈ edges.map ends
  decide +kernel

theorem candidates_count : (candidates edges).length = 16 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem certificate : test job.goal (candidates edges) 3 4 job.start
    (job.terms.map Prod.snd) = false := by decide +kernel

theorem incompatible {ls : Layers Q} (h : Solution job false ls) :
    3 < ls.length ∨ 4 < ls.flatten.length := by
  by_contra! hb
  exact exclude cover certificate h hb.1 hb.2

end QatlibQuantumCircuits.Hopps25.Trade
