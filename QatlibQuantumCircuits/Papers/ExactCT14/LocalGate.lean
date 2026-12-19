module

public import QatlibQuantumCircuits.Papers.ExactCT14.Elementary
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# The Clifford+T building blocks

Boolean fibres use Qatlib's Hadamard and Pauli X. The controlled letter is
the corresponding CNOT slice, checked also against its ordinary two-wire
matrix. S and T use exactly the phases of §1.1, including global phase.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Qatlib.Foundations.PureStateMath Matrix

namespace CT

/-- Two amplitudes, indexed as in Qatlib. -/
abbrev Vec := QState Bool

/-- Normalized sum and difference. -/
def mix (v : Vec) (b : Bool) : ℂ :=
  if b then (v false - v true)/rTwo else (v false + v true)/rTwo

/-- A conditional exchange of the two amplitudes. -/
def toggle (c : Bool) (v : Vec) (b : Bool) := v (b ^^ c)

/-- Apply a phase on the high state of a wire. -/
def ph (z : ℂ) (v : Vec) (b : Bool) := if b then z * v b else v b

theorem mix_apply (v : Vec) : ApplyGate Hadamard v = mix v := by
  funext b
  cases b <;> simp [ApplyGate,mulVec,dotProduct,Hadamard,mix,rTwo] <;> ring

theorem mix_twice (v : Vec) : mix (mix v) = v := by
  rw [← mix_apply,← mix_apply,ApplyGate,ApplyGate,mulVec_mulVec,hadamard_mul_self,one_mulVec]

/-- T as a one-level matrix on the high state. -/
def T : Matrix Bool Bool ℂ := (Elem.phase true).mat

/-- S is the square of T. -/
def S : Matrix Bool Bool ℂ := T * T

theorem t_apply (v : Vec) : ApplyGate T v = ph ζ v := by
  rw [ApplyGate,T,Elem.mat_vec]
  funext b
  cases b <;> simp [Elem.act,ph]

theorem s_apply (v : Vec) : ApplyGate S v = ph Complex.I v := by
  rw [ApplyGate,S,← mulVec_mulVec]
  change ApplyGate T (ApplyGate T v) = _
  rw [t_apply,t_apply]
  funext b
  cases b <;> simp [ph,← mul_assoc,← pow_two,phase_sq]

/-- The low control selects identity and the high control selects X. -/
def controlledX (c : Bool) : Matrix Bool Bool ℂ := if c then PauliX else 1

theorem x_apply (c : Bool) (v : Vec) : ApplyGate (controlledX c) v = toggle c v := by
  cases c
  · funext b; simp [ApplyGate,controlledX,toggle]
  · funext b
    exact (applyGate_permMatrix (σ:=Bool.not) (by intro z; simp) v b).trans
      (by simp [toggle])

/-- Agreement with Qatlib's CNOT on entangled two-wire inputs. -/
theorem cnot_slice (v : QState (Bool × Bool)) (c t : Bool) :
    ApplyGate CNOT v (c,t) = ApplyGate (controlledX c) (fun b => v (c,b)) t := by
  rw [CNOT,applyGate_permMatrix cnotFlip_involutive,x_apply]
  rfl

/-- Local alphabet. The type of controls excludes the target position. -/
inductive Prim (α : Type*) where
  | h | s | t | cx (i : α)

namespace Prim

variable {α : Type*}

/-- Local matrix at fixed control bits. -/
def mat (x : α → Bool) : Prim α → Matrix Bool Bool ℂ
  | .h => Hadamard
  | .s => S
  | .t => T
  | .cx i => controlledX (x i)

theorem unitary (x : α → Bool) (g : Prim α) : mat x g ∈ unitaryGroup Bool ℂ := by
  cases g with
  | h => exact hadamard_unitary
  | t => exact (Elem.phase true).unitary
  | s => exact (unitaryGroup Bool ℂ).mul_mem (Elem.phase true).unitary (Elem.phase true).unitary
  | cx i =>
    simp only [mat,controlledX]
    split
    · exact pauliX_unitary
    · exact (unitaryGroup Bool ℂ).one_mem

/-- Local words in matrix order, acting first with the rightmost letter. -/
def run (x : α → Bool) : List (Prim α) → Vec → Vec
  | [], v => v
  | g::gs, v => ApplyGate (mat x g) (run x gs v)

variable (x : α → Bool) (w v : List (Prim α)) (u : Vec)

@[simp] theorem run_nil : run x [] u = u := rfl

theorem run_append : run x (w++v) u = run x w (run x v u) := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [List.cons_append,run,ih]

@[simp] theorem run_h : run x (.h::w) u = mix (run x w u) := mix_apply _
@[simp] theorem run_s : run x (.s::w) u = ph Complex.I (run x w u) := s_apply _
@[simp] theorem run_t : run x (.t::w) u = ph ζ (run x w u) := t_apply _
@[simp] theorem run_cx (i : α) : run x (.cx i::w) u = toggle (x i) (run x w u) := x_apply _ _

end Prim

end CT

end QatlibQuantumCircuits.ExactCT14
