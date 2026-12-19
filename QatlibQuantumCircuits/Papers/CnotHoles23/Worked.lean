module

public import QatlibQuantumCircuits.Papers.CnotHoles23.RowCertificate

/-!
# Four logical wires and four named cuts

Murphy and Kissinger, arXiv:2308.16496v1, Figures 3–4 and 6–8. The
chronological words use the top wire as wire 0. Indices 0,1,2,3 of the
hole type correspond to the temporal inputs 4,5,6,7 and plugs V,H,U,W.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Example

open BinaryCircuit Check Matrix Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

abbrev L := Fin 4
abbrev Q := Fin 4 ⊕ Fin 4

def g (i j : L) (h : i ≠ j := by decide) : Cnot L := ⟨i,j,h⟩
def fig3 := [g 3 2,g 0 2,g 2 1,g 3 2,g 3 0,g 0 2]
def fig4 := [g 3 2,g 3 1,g 2 1,g 3 0,g 0 1]
def simpleSteps : List (Pivot L) :=
  [⟨0,[g 0 1,g 3 0]⟩,⟨1,[g 2 1,g 3 1]⟩,⟨2,[g 3 2]⟩]

def small : Mat L := Matrix.of ![![1,0,0,1],![1,1,1,1],![0,0,1,1],![0,0,0,1]]

theorem small_input : circuitParity fig3 = small := certifies _ _ (by decide +kernel)

theorem small_trace : check small simpleSteps := by decide +kernel

theorem small_reduction : circuitParity (allMoves simpleSteps) * circuitParity fig3 = 1 := by
  rw [small_input];exact reduced small_trace

theorem small_output : circuitParity fig4 = circuitParity fig3 :=
  GreedyCnot22.reverse_synthesizes (allMoves simpleSteps) _ small_reduction

theorem small_count : fig3.length = 6 ∧ fig4.length = 5 := by decide

theorem small_circuit : Denote 1 (compile fig4) = Denote 1 (compile fig3) :=
  denote_eq small_output

/-- Equation (1). The holes on different wires are named by occurrence. -/
def original : Word L L :=
  [.cx (g 0 2),.cx (g 1 0),.hole 2 2,.hole 1 0,.cx (g 3 2),.cx (g 0 2),
   .cx (g 2 1),.cx (g 0 3),.hole 2 3,.cx (g 3 2),.cx (g 1 2),.cx (g 0 1),
   .cx (g 2 1),.cx (g 3 2),.cx (g 2 1),.hole 1 1,.cx (g 2 0)]

/-- Figure 8. The first two cuts occur in the opposite order. -/
def rebuilt : Word L L :=
  [.cx (g 1 2),.cx (g 1 0),.cx (g 0 2),.hole 1 0,.cx (g 0 1),.hole 2 2,
   .cx (g 0 3),.cx (g 3 1),.cx (g 3 2),.cx (g 2 1),.hole 2 3,.cx (g 0 2),
   .cx (g 1 2),.hole 1 1,.cx (g 3 2),.cx (g 2 0)]

def label (i : Fin 8) : Q := finSumFinEquiv.symm i

def op (i j : Fin 8) (h : i ≠ j := by decide) : Cnot Q :=
  ⟨label i,label j,finSumFinEquiv.symm.injective.ne h⟩

/-- The full parity matrix in Figure 6, with no omitted inactive columns. -/
def printed : Mat Q :=
  let M : Mat (Fin 8) := Matrix.of
    ![![0,0,0,1,1,0,1,1],![0,1,0,0,0,0,0,0],![1,0,1,0,0,0,0,0],![1,1,0,1,0,0,0,0],
      ![1,1,0,0,1,0,1,0],![0,0,0,0,0,1,0,0],![1,1,0,1,0,0,1,0],![1,1,0,1,1,0,1,1]]
  M.submatrix finSumFinEquiv finSumFinEquiv

/-- Figure 7 leaves wire 2 already isolated. Appending its empty step
turns the listed elimination into an enumeration of all eight vertices. -/
def table : List (Pivot Q) :=
  [⟨label 5,[]⟩,⟨label 7,[op 7 0,op 3 7,op 4 7,op 0 7]⟩,
   ⟨label 6,[op 6 4,op 3 6]⟩,⟨label 3,[op 3 4,op 0 3]⟩,
   ⟨label 4,[op 0 4]⟩,⟨label 0,[op 0 2,op 1 0]⟩,⟨label 1,[op 1 2]⟩,⟨label 2,[]⟩]

theorem full_input : parity original = printed := certifies _ _ (by decide +kernel)

theorem row_labels : ∀ i : L, live (finish 1 original) i = label (![0,5,7,3] i) := by
  decide +kernel

theorem hole_labels : ∀ h : L, saved (finish 1 original) h = label (![1,4,2,6] h) := by
  decide +kernel

theorem initial_rectangle : ∀ i j,
    activeRows (finish 1 original) (parity original) i j = printed (label (![0,5,7,3] i)) j := by
  intro i j
  rw [full_input,activeRows,of_apply,row_labels]

theorem all_pivots : check printed table := by decide +kernel

theorem each_pivot (l : List (Pivot Q)) (a : Pivot Q) (r : List (Pivot Q))
    (h : table = l ++ a::r) : Fixed (circuitParity (allMoves l ++ a.moves) * printed) a.site :=
  pivot l a r (h ▸ all_pivots)

theorem full_reduction : circuitParity (allMoves table) * parity original = 1 := by
  rw [full_input];exact reduced all_pivots

end QatlibQuantumCircuits.CnotHoles23.Example
