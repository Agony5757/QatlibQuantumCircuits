module

public import QatlibQuantumCircuits.Papers.CnotHoles23.RowCertificate
public import QatlibQuantumCircuits.Papers.Hopps25.Uniform
public import QatlibQuantumCircuits.Papers.CnotHoles23.CutVertex

/-!
# The three-wire example of Figure 1

The shadings in (a) and (e) omit the surrounding Hadamard and X-rotation
layers. The SWAP in (a) is expanded using adjacent CNOTs. Occurrences
follow the labels in the figure, in the order 011, 110, 101.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Figure

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

abbrev Q := Fin 3

def a : Cnot Q := ⟨0,1,by decide⟩
def b : Cnot Q := ⟨1,2,by decide⟩
def c : Cnot Q := ⟨2,1,by decide⟩
def edges := [a,b,c,GraphCnot23.dual a]

def raw : Word Q Q :=
  [.cx b,.hole 2 0,.cx b,.cx a,.hole 1 1,.cx a,
    .cx b,.cx c,.cx b,.cx a,.hole 1 2,.cx a]

def result : Word Q Q :=
  [.cx b,.hole 2 0,.cx a,.hole 1 1,.cx c,.hole 1 2,.cx a,.cx b]

def goal : Mat Q := !![1,0,0; 0,0,1; 0,1,0]

def terms : List (Record Q Q) :=
  [(0,![0,1,1]),(1,![1,1,0]),(2,![1,0,1])]

def job : Job Q Q := ⟨CutVertex.line,1,goal,terms⟩

def trace {V H : Type*} [DecidableEq V] : Word V H → Mat V → List (Record V H)
  | [],_ => []
  | .cx g :: w,A => trace w (A.updateRow g.target (A g.target + A g.control))
  | .hole i h :: w,A => (h,A i) :: trace w A

theorem trace_eq {V H : Type*} [Fintype V] [DecidableEq V] (w : Word V H) (A : Mat V) :
    trace w A = records w A := by
  induction w generalizing A with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [trace,records,Cnot.parity_mul,ih]

theorem raw_table : records raw 1 = terms := by rw [← trace_eq]; decide +kernel
theorem result_table : records result 1 = terms := by rw [← trace_eq]; decide +kernel

theorem raw_goal : circuitParity (cnotList raw) = goal := Check.certifies _ _ (by decide +kernel)
theorem result_goal : circuitParity (cnotList result) = goal := Check.certifies _ _ (by decide +kernel)

theorem first_step : b.parity * (1 : Mat Q) = !![1,0,0; 0,1,0; 0,1,1] := by
  rw [Cnot.parity_mul]
  decide +kernel

theorem raw_realizes : job.Realizes raw := by
  refine ⟨?_,?_,raw_table ▸ List.Perm.refl _⟩
  · simp [raw,cnotList,job,a,b,c,SimpleGraph.fromRel,CutVertex.line]
  · change circuitParity _ * 1 = goal
    rw [mul_one,raw_goal]

theorem result_realizes : job.Realizes result := by
  refine ⟨?_,?_,result_table ▸ List.Perm.refl _⟩
  · simp [result,cnotList,job,a,b,c,SimpleGraph.fromRel,CutVertex.line]
  · change circuitParity _ * 1 = goal
    rw [mul_one,result_goal]

theorem figure_run (δ θ : Q → ℝ) (ψ : QState (Reg 3)) :
    Run 1 (program raw δ θ) ψ = Run 1 (program result δ θ) ψ :=
  substitute raw_realizes result_realizes rfl δ θ ψ

theorem saving : (cnotList raw).length = 9 ∧ (cnotList result).length = 5 ∧
    (cuts raw).length = 3 ∧ (cuts result).length = 3 := by decide +kernel

end QatlibQuantumCircuits.Hopps25.Figure
