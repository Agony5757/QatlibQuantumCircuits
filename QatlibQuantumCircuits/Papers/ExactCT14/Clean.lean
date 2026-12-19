module

public import QatlibQuantumCircuits.Papers.ExactCT14.Physical
public import QatlibQuantumCircuits.Papers.ExactCT14.Conjunction

/-!
# The clean subspace and its compilation rules

One program must work simultaneously on every complex input. Clean return makes
it possible to concatenate the realizations while reusing the same wire.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

variable {n : ℕ}

/-- Exact embedding with the auxiliary wire initialized to zero. -/
def clean (ψ : QState (Reg n)) : QState (Space n) := fun p => if p.2 then 0 else ψ p.1

/-- An exact clean-wire implementation with a gate budget. -/
def Realizes (f : QState (Reg n) → QState (Reg n)) (c : ℕ) : Prop :=
  ∃ w : List (Letter n), w.length ≤ c ∧ ∀ ψ, execute w (clean ψ) = clean (f ψ)

variable {f g : QState (Reg n) → QState (Reg n)} {c d : ℕ}

/-- Use the same physical word at a larger budget. -/
theorem Realizes.mono (h : Realizes f c) (le : c ≤ d) : Realizes f d := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw.trans le,he⟩

/-- Compose words in matrix order on one and the same ancillary bit. -/
theorem Realizes.comp (h : Realizes f c) (k : Realizes g d) :
    Realizes (fun ψ => f (g ψ)) (c+d) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  exact ⟨w++v,by rw [List.length_append]; omega,fun ψ => by rw [execute_append,hf,he]⟩

theorem Realizes.eq (h : Realizes f c) (e : ∀ ψ x, f ψ x = g ψ x) : Realizes g c :=
  (show f = g from funext fun ψ => funext (e ψ)) ▸ h

/-- The very same sequence gives the Qatlib execution and both resource counts. -/
theorem Realizes.program (h : Realizes f c) :
    ∃ w : List (Letter n), IsUnitaryCircuit (compile w) ∧ QueryCount (compile w) = 0 ∧
      GateCount (compile w) = w.length ∧ w.length ≤ c ∧
      ∀ ψ, Run 1 (compile w) (clean ψ) = clean (f ψ) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨hu,hq,hg,hr⟩ := compiled w
  exact ⟨w,hu,hq,hg,hw,fun ψ => (hr _).trans (he ψ)⟩

private theorem run_zero {α : Type*} (x : α → Bool) (w : List (Prim α)) :
    Prim.run x w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Prim.run,ih,ApplyGate,Matrix.mulVec_zero]

/-- The data operation represented by a local target word. -/
def atTarget (t : Fin n) (w : List (Prim (Other t))) (ψ : QState (Reg n)) (x : Reg n) :=
  Prim.run (controls t x) w (fun b => ψ (Function.update x t b)) (x t)

/-- Every data-only word lifts to a clean physical circuit with its exact length. -/
theorem target_realizes (t : Fin n) (w : List (Prim (Other t))) :
    Realizes (atTarget t w) w.length := by
  refine ⟨w.map (.data t),by simp,fun ψ => ?_⟩
  funext p
  obtain ⟨x,b⟩ := p
  have e := congrFun (execute_data t w (clean ψ) (x,b)) (x t)
  simp only [Wire.slice,dataWire,Function.update_eq_self] at e
  rw [e]
  cases b
  · rfl
  · change Prim.run (controls t x) w 0 (x t) = 0
    rw [run_zero]
    rfl

/-- Phase every data basis state meeting the two controls. -/
def phaseIf (s t : Test (Fin n)) (ψ : QState (Reg n)) (x : Reg n) :=
  if s.on x && t.on x then ζ*ψ x else ψ x

/-- Computing and uncomputing a mark costs at most 65 elementary Clifford+T
gates. Both amplitudes of the clean bit are checked. -/
theorem mark_realizes (s t : Test (Fin n)) : Realizes (phaseIf s t) 65 := by
  refine ⟨(Prim.mark s t).map Letter.aux,by simpa using Prim.mark_length s t,fun ψ => ?_⟩
  funext p
  obtain ⟨x,b⟩ := p
  have e := congrFun (execute_aux (Prim.mark s t) (clean ψ) (x,b)) b
  exact e.trans (Prim.mark_clean x s t (ψ x) b)

end QatlibQuantumCircuits.ExactCT14.CT
