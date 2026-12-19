module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Cube
public import QatlibQuantumCircuits.Papers.ApproxDiag24.PathStages

/-!
# Losing the pivot with the printed half-open slice

The original path is 000, 100, 110, 111, 101. The chord returns to
100, and 010 is a new neighbor of 110.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.SliceError

open QatlibQuantumCircuits.ApproxDiag24.Path

abbrev Row := Mask (Fin 3)
def a : Row := ![1,0,0]
def b : Row := ![1,1,0]
def c : Row := ![1,1,1]
def d : Row := ![1,0,1]
def x : Row := ![0,1,0]
def p : List Row := [0,a,b,c,d]

def printed (l : List Row) (i : ℕ) (y : Row) :=
  l.take i ++ (l.drop (i+1)).reverse ++ [y]

theorem start : Valid Neighbor p := by
  simp only [Valid,p,List.isChain_cons_cons,Neighbor,List.isChain_singleton]
  decide +kernel

theorem repair : Valid Neighbor [0,a,d,c,b,x] ∧ Grows p [0,a,d,c,b,x] x := by
  apply rotate (l := [0]) (a := a) (b := b) (r := [c,d]) (z := d)
    (fun h => Neighbor.symm h) start rfl
  · unfold Neighbor; decide +kernel
  · unfold Neighbor; decide +kernel
  · decide +kernel

theorem pivot_lost :
    a ∈ p ∧ a ∉ printed p 1 x ∧ (printed p 1 x).length = p.length ∧
    ¬ (printed p 1 x).IsChain Neighbor := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro h
  have he : Neighbor (0 : Row) d := (List.isChain_cons_cons.mp
    (show [0,d,c,b,x].IsChain Neighbor from h)).1
  exact (show ¬ Neighbor (0 : Row) d by unfold Neighbor; decide +kernel) he

end QatlibQuantumCircuits.ApproxDiag24.SliceError
