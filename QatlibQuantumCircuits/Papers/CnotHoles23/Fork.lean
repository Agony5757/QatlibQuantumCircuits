module

public import QatlibQuantumCircuits.Papers.CnotHoles23.FrontInsert

/-!
# Why the holes must be chains

The relation (0,1),(0,2) has no self-loop. Both choices of the first
hole succeed after swapping two initially disjoint CNOTs. With X at
both holes the final state depends on that choice. This concerns the
unrestricted binary relation in Definition 2.1, not cuts of a circuit.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Fork

open BinaryCircuit Qatlib.Foundations.PureStateMath Matrix

abbrev Q := Fin 5

def wire (b : Bool) : Q := if b then 2 else 1
def out (b : Bool) : Q := if b then 4 else 3
def initialGate (b : Bool) : Cnot Q := ⟨wire b,out b,by cases b <;> decide⟩
def finalGate (b : Bool) : Cnot Q := ⟨0,out b,by cases b <;> decide⟩

def source (b : Bool) : Comb Q Bool :=
  ⟨[.cx (initialGate b),.cx (initialGate (!b))],Finset.univ,fun _ => 0,wire⟩

def middle (b : Bool) : Comb Q Bool :=
  ⟨[.hole 0 b,.cx (finalGate b),.cx (initialGate (!b))],{!b},fun _ => 0,wire⟩

def result (b : Bool) : Comb Q Bool :=
  ⟨[.hole 0 b,.cx (finalGate b),.hole 0 (!b),.cx (finalGate (!b))],∅,fun _ => 0,wire⟩

theorem disjoint :
    (initialGate false).control ≠ (initialGate true).control ∧
    (initialGate false).target ≠ (initialGate true).target ∧
    (initialGate false).control ≠ (initialGate true).target ∧
    (initialGate false).target ≠ (initialGate true).control := by decide

theorem same_input :
    (source false).pending = (source true).pending ∧
    (source false).source = (source true).source ∧
    (source false).dest = (source true).dest ∧
    circuitParity (cnotList (source false).gates) =
      circuitParity (cnotList (source true).gates) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change circuitParity [initialGate false,initialGate true] =
    circuitParity [initialGate true,initialGate false]
  simp [circuitParity]
  exact reorder_cnot _ _ (by decide) (by decide)

theorem first (b : Bool) : Fill (source b) b (middle b) := by
  refine ⟨Finset.mem_univ _,⟨?_,[],(source b).gates,rfl,by simp [Absent],?_,?_⟩,?_,?_⟩
  · cases b <;> decide
  · cases b <;> simp [source,initialGate,wire,out,Absent,skips]
  · cases b <;> rfl
  · cases b <;> decide
  · intro k hk
    have h : k = !b := Finset.mem_singleton.mp hk
    subst k
    cases b <;> decide

theorem second (b : Bool) : Fill (middle b) (!b) (result b) := by
  refine ⟨Finset.mem_singleton_self _,⟨?_,[.hole 0 b,.cx (finalGate b)],
    [.cx (initialGate (!b))],rfl,?_,?_,?_⟩,?_,?_⟩
  · cases b <;> decide
  · cases b <;> simp [middle,finalGate,wire,out,Absent,skips]
  · cases b <;> simp [middle,initialGate,wire,out,Absent,skips]
  · cases b <;> rfl
  · simp [middle,result]
  · simp [result]

/-- The derivations make no reference to the chosen one-wire matrices. -/
theorem both (b : Bool) : Process (source b) [b,!b] (result b) ∧ (result b).pending = ∅ :=
  ⟨.cons (first b) (.cons (second b) (.nil _)),rfl⟩

noncomputable def flip : Local := permMatrix (fun b => b+1)

theorem flip_unitary : flip ∈ unitaryGroup F ℂ :=
  permMatrix_unitary (by intro b; exact (show ∀ c : F, c+1+1=c by decide) b)

theorem flip_step (i : Q) (ψ : Amplitudes Q) (x : Bits Q) :
    localAction i flip ψ x = ψ (Function.update x i (x i + 1)) := by
  exact applyGate_permMatrix (σ:=fun b : F => b+1)
    (by intro b; exact (show ∀ c : F, c+1+1=c by decide) b)
    (fun b => ψ (Function.update x i b)) (x i)

/-- On the zero input, wire 3 is set precisely when its CNOT is the first. -/
theorem order_matters :
    play (fun _ => flip) (result false).gates (Ket 0) ≠
    play (fun _ => flip) (result true).gates (Ket 0) := by
  intro h
  have he := congrFun h (fun i => if i = (3:Q) then 1 else 0)
  simp only [play,result,List.foldl_cons,List.foldl_nil,step,Function.comp_apply,flip_step,
    ket_apply] at he
  split_ifs at he <;> first | contradiction | norm_num at he

end QatlibQuantumCircuits.CnotHoles23.Fork
