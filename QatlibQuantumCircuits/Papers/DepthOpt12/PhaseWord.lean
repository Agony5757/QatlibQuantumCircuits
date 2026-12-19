module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reading a parity phase word from a CNOT+T circuit

Amy et al., arXiv:1206.0758v3, §6.4, Lemma 2. The output matrix acts on columns
of bits. Each T records one nonzero binary row, in chronological order, including
repeated rows. Its exponent is an ordinary natural sum, not binary addition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open BinaryCircuit Matrix

abbrev Bit := ZMod 2
abbrev Bits (V : Type*) := V → Bit

/-- A chronological instruction. -/
inductive Gate (V : Type*) where
  | cx (g : Cnot V)
  | t (i : V)

variable {V : Type*}

/-- Only the T letters contribute to this count. -/
def tcount (w : List (Gate V)) : ℕ := w.countP (fun g => match g with | .t _ => true | _ => false)

/-- Forget the phases. -/
def linear : List (Gate V) → List (Cnot V)
  | [] => []
  | .cx g :: w => g :: linear w
  | .t _ :: w => linear w

def network (w : List (Cnot V)) : List (Gate V) := w.map Gate.cx
def parallel (is : List V) : List (Gate V) := is.map Gate.t

theorem tcount_append (w v : List (Gate V)) : tcount (w++v) = tcount w + tcount v :=
  List.countP_append

@[simp] theorem tcount_network (w : List (Cnot V)) : tcount (network w) = 0 := by
  induction w with
  | nil => rfl
  | cons g w ih => exact ih

@[simp] theorem tcount_parallel (is : List V) : tcount (parallel is) = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [tcount,parallel] at ih ⊢

variable [Fintype V]

/-- Sum of parity bits as an integer exponent. -/
def exponent (fs : List (Bits V)) (x : Bits V) : ℕ := (fs.map fun f => (f ⬝ᵥ x).val).sum

theorem exponent_append (u v : List (Bits V)) (x : Bits V) :
    exponent (u++v) x = exponent u x + exponent v x := by simp [exponent]

theorem exponent_perm {u v : List (Bits V)} (h : u.Perm v) (x : Bits V) :
    exponent u x = exponent v x := (h.map (fun f => (f ⬝ᵥ x).val)).sum_eq

variable [DecidableEq V]

/-- Record the exact basis label and accumulated exponent of the chronological word. -/
def act : List (Gate V) → Bits V → Bits V × ℕ
  | [], x => (x,0)
  | .cx g :: w, x => act w (g.parity *ᵥ x)
  | .t i :: w, x => ((act w x).1,(x i).val + (act w x).2)

theorem act_append (w v : List (Gate V)) (x : Bits V) :
    act (w++v) x = ((act v (act w x).1).1,(act w x).2 + (act v (act w x).1).2) := by
  induction w generalizing x with
  | nil => simp [act]
  | cons a w ih =>
    cases a with
    | cx g => exact ih _
    | t i => simp only [List.cons_append,act,ih,Nat.add_assoc]

/-- A row acting on a column is one parity test. -/
def coord (i : V) : Bits V := (1 : Matrix V V Bit) i

theorem coord_apply (i : V) (x : Bits V) : coord i ⬝ᵥ x = x i :=
  congrFun (one_mulVec x) i

/-- Pull back the phase terms of the tail through each CNOT. -/
def forms : List (Gate V) → List (Bits V)
  | [] => []
  | .cx g :: w => (forms w).map (fun f => f ᵥ* g.parity)
  | .t i :: w => coord i :: forms w

theorem forms_length (w : List (Gate V)) : (forms w).length = tcount w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [forms,ih,tcount]

theorem cons_parity (g : Cnot V) (w : List (Cnot V)) :
    circuitParity (g::w) = circuitParity w * g.parity := by
  simp [circuitParity]

/-- The normal form computes exactly the output and all phase terms. -/
theorem normal (w : List (Gate V)) (x : Bits V) :
    act w x = (circuitParity (linear w) *ᵥ x,exponent (forms w) x) := by
  induction w generalizing x with
  | nil => simp [act,linear,circuitParity,forms,exponent]
  | cons a w ih =>
    cases a with
    | cx g =>
      simp [act,ih,linear,forms,cons_parity,exponent,Function.comp_def,dotProduct_mulVec,
        mulVec_mulVec]
    | t i =>
      simp [act,ih,linear,forms,exponent,coord_apply]

/-- The extracted binary function is invertible. -/
theorem parity_unit (w : List (Cnot V)) : IsUnit (circuitParity w) := by
  exact ⟨⟨circuitParity w,circuitParity w.reverse,by simpa using circuitParity_rev_mul w.reverse,
    circuitParity_rev_mul w⟩, rfl⟩

/-- A real T wire never carries the identically zero linear function. -/
theorem forms_nonzero (w : List (Gate V)) : ∀ f ∈ forms w, f ≠ 0 := by
  induction w with
  | nil => simp [forms]
  | cons a w ih =>
    intro f hf
    cases a with
    | cx g =>
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hf
      intro he
      have e := congrArg (fun r => r ᵥ* g.parity) he
      simp only [vecMul_vecMul,g.parity_sq,vecMul_one,zero_vecMul] at e
      exact ih l hl e
    | t i =>
      rcases List.mem_cons.mp hf with rfl|hf
      · intro he
        have e := congrFun he i
        simp [coord] at e
      · exact ih _ hf

/-- Pure CNOT blocks carry no phase. -/
theorem act_network (w : List (Cnot V)) (x : Bits V) :
    act (network w) x = (circuitParity w *ᵥ x,0) := by
  induction w generalizing x with
  | nil => simp [network,act,circuitParity]
  | cons g w ih =>
    change act (network w) (g.parity *ᵥ x) = _
    rw [ih,cons_parity,mulVec_mulVec]

/-- A list of distinct T targets is one parallel T layer. The equation also
tracks multiplicities when the sequential list has repetitions. -/
theorem act_parallel (is : List V) (x : Bits V) :
    act (parallel is) x = (x,(is.map fun i => (x i).val).sum) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change act (.t i :: parallel is) _ = _
    simp only [act,ih,List.map_cons,List.sum_cons]

end QatlibQuantumCircuits.DepthOpt12.Phase
