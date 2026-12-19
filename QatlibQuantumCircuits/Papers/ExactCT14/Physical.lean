module

public import QatlibQuantumCircuits.Papers.ExactCT14.WireLift
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

/-!
# Physical circuits with one auxiliary wire

Only H, S, T and a single-control X can occur. Distinct control and target
indices are enforced by the alphabet. Local words are written in matrix order,
so the query-free Qatlib circuit uses the reverse list.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT

open Qatlib.Foundations.PureStateMath Matrix
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The data register followed by one ancillary bit. -/
abbrev Space (n : ℕ) := Reg n × Bool

/-- Counting the physical wires. -/
def wireEquiv (n : ℕ) : Space n ≃ Reg (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool))

variable {n : ℕ}

/-- A data-wire control cannot be the selected target. -/
abbrev Other (t : Fin n) := {i : Fin n // i ≠ t}

/-- Read every data bit other than the target. -/
def controls (t : Fin n) (x : Reg n) : Other t → Bool := fun i => x i.val

/-- Replace one of the data bits. -/
def dataWire (t : Fin n) : Wire (Space n) where
  get := fun p => p.1 t
  set := fun p b => (Function.update p.1 t b,p.2)
  read_write := by intro x b; simp
  write_read := by intro x; simp
  overwrite := by intro x a b; simp

/-- Replace the single auxiliary bit, leaving the data unchanged. -/
def auxWire (n : ℕ) : Wire (Space n) where
  get := Prod.snd
  set := fun p b => (p.1,b)
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

/-- A physical letter targets either a data bit or the auxiliary bit. -/
inductive Letter (n : ℕ) where
  | data (t : Fin n) (g : Prim (Other t))
  | aux (g : Prim (Fin n))

/-- One Qatlib matrix per physical letter. -/
def Letter.mat : Letter n → Matrix (Space n) (Space n) ℂ
  | .data t g => (dataWire t).lift fun p => Prim.mat (controls t p.1) g
  | .aux g => (auxWire n).lift fun p => Prim.mat p.1 g

private theorem controls_fixed (t : Fin n) (x : Reg n) (b : Bool) :
    controls t (Function.update x t b) = controls t x := by
  funext i
  simp [controls,i.property]

theorem Letter.unitary (g : Letter n) : g.mat ∈ unitaryGroup (Space n) ℂ := by
  cases g with
  | data t g =>
    apply Wire.unitary _ _ _ (fun _ => Prim.unitary _ _)
    intro p b
    simp only [dataWire,controls_fixed]
  | aux g => exact Wire.unitary _ _ (by intros; rfl) (fun _ => Prim.unitary _ _)

/-- Matrix order on the physical alphabet. -/
def execute : List (Letter n) → QState (Space n) → QState (Space n)
  | [], ψ => ψ
  | g::w, ψ => ApplyGate g.mat (execute w ψ)

theorem execute_append (w v : List (Letter n)) (ψ : QState (Space n)) :
    execute (w++v) ψ = execute w (execute v ψ) := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [List.cons_append,execute,ih]

/-- Pass a whole one-target word to a data fibre. -/
theorem execute_data (t : Fin n) (w : List (Prim (Other t))) (ψ : QState (Space n)) (x : Space n) :
    (dataWire t).slice (execute (w.map (.data t)) ψ) x =
      Prim.run (controls t x.1) w ((dataWire t).slice ψ x) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons,execute,Letter.mat,Prim.run]
    rw [Wire.slice_apply,ih]
    intro p b
    simp only [dataWire,controls_fixed]

/-- Pass a whole one-target word to the auxiliary fibre. -/
theorem execute_aux (w : List (Prim (Fin n))) (ψ : QState (Space n)) (x : Space n) :
    (auxWire n).slice (execute (w.map Letter.aux) ψ) x =
      Prim.run x.1 w ((auxWire n).slice ψ x) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons,execute,Letter.mat,Prim.run]
    rw [Wire.slice_apply,ih]
    intros; rfl

/-- Chronological Qatlib program. -/
def compile (w : List (Letter n)) : Circuit (Space n) :=
  w.reverse.map fun g => Step.gate g.mat

/-- Every physical word compiles to unitaries, with zero queries and one gate per
letter. The same circuit acts correctly on every input. -/
theorem compiled (w : List (Letter n)) :
    IsUnitaryCircuit (compile w) ∧ QueryCount (compile w) = 0 ∧
    GateCount (compile w) = w.length ∧ ∀ ψ, Run 1 (compile w) ψ = execute w ψ := by
  induction w with
  | nil => simp [compile,execute]
  | cons g w ih =>
    obtain ⟨hu,hq,hg,hr⟩ := ih
    have e : compile (g::w) = compile w ++ [Step.gate g.mat] := by simp [compile]
    rw [e,isUnitaryCircuit_append,queryCount_append,gateCount_append]
    simp [hu,hq,hg,g.unitary,QueryCount,GateCount,run_append,hr,Run,execute]

end QatlibQuantumCircuits.ExactCT14.CT
