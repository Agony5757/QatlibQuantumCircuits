module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.InitialX

/-!
# Loop count for the printed circuit pseudocode

A path with a sentinel, a first phase, and C more vertices has length
C+2. Each subsequent vertex supplies one directed CNOT and one rotation.
The extra initial X is charged separately.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.Literal

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

variable {V H : Type*}

def rest (xs : List (Cnot V × V × H)) : Word V H :=
  xs.flatMap fun (g,i,h) => [.cx g,.hole i h]

def suffix (i : V) (h : H) (xs : List (Cnot V × V × H)) := Event.hole i h :: rest xs

theorem per_vertex (xs : List (Cnot V × V × H)) :
    cnotList (rest xs) = xs.map Prod.fst ∧ cuts (rest xs) = xs.map Prod.snd := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨g,i,h⟩ := x
    exact ⟨congrArg (g :: ·) ih.1,congrArg ((i,h) :: ·) ih.2⟩

theorem count_at_cap (i : V) (h : H) (xs : List (Cnot V × V × H)) {C : ℕ}
    (hc : xs.length + 2 = C + 2) :
    (cnotList (suffix i h xs)).length = C ∧ (cuts (suffix i h xs)).length = C + 1 := by
  change (cnotList (rest xs)).length = _ ∧ ((i,h) :: cuts (rest xs)).length = _
  rw [(per_vertex xs).1,(per_vertex xs).2,List.length_map,List.length_cons,List.length_map]
  omega

theorem actual_cost {n : ℕ} (t i : Fin n) (h : H) (xs : List (Cnot (Fin n) × Fin n × H))
    (δ θ : H → ℝ) :
    IsUnitaryCircuit (leading t (suffix i h xs) δ θ) ∧ QueryCount (leading t (suffix i h xs) δ θ) = 0 ∧
    GateCount (leading t (suffix i h xs) δ θ) = 2*xs.length+2 := by
  obtain ⟨hx,hy⟩ := count_at_cap i h xs (C := xs.length) rfl
  obtain ⟨ha,hb,hc⟩ := physical_cost (fun z => Hopps25.rotate (δ z) (θ z))
    (fun _ => Hopps25.rotate_unitary _ _) (suffix i h xs)
  rw [leading,isUnitaryCircuit_gate,queryCount_gate,gateCount_gate,Hopps25.program,hc,hx,hy]
  exact ⟨⟨physical_unitary _ Fork.flip_unitary,ha⟩,hb,by omega⟩

end QatlibQuantumCircuits.ApproxDiag24.Literal
