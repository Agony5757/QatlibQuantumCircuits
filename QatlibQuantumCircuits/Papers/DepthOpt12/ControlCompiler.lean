module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlCost

/-!
# Theorem 1 for the full primitive gate set

The same control and, when needed, the same initialized work bit are used
in every factor. The two policies have separate concrete schedules. Each
circuit simulates controlled action on the exact input word.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Figures Check Qatlib.Foundations.PureStateMath ExactCT14.CT
open Qatlib.Foundations.QueryWordCore.Circuit

variable {W A : Type*}

/-- Keep matrix order. The proof argument ensures no work bit is requested
for a T-free circuit. -/
def assemble (fast : Bool) :
    (w : List (Instr W)) → (0 < (bill w).t → A) → Layers (Line W A)
  | [],_ => []
  | g::w,a =>
    replace fast g (fun h => a (h.trans_le (Nat.le_add_right _ (bill w).t))) ++
    assemble fast w (fun h => a (h.trans_le (Nat.le_add_left _ (price g).t)))

def workspace (b : Bill) := if b.t = 0 then 0 else 1

def program (fast : Bool) (w : List (Instr W)) : Layers (Line W (Fin (workspace (bill w)))) :=
  assemble fast w (fun h => ⟨0,by simp [workspace,h.ne']⟩)

variable [DecidableEq W] [DecidableEq A] [Fintype W] [Fintype A]

theorem replace_correct (fast : Bool) (g : Instr W) (a : 0 < (price g).t → A) :
    Implements (replace fast g a) (gate g) := by
  have hp (i : W) : Implements (A:=A) (placeLayers (sites i) fig5b.phases) (gate ⟨i,.p⟩) := by
    apply controlled_site _ _ _ S (by intro; rfl)
    rw [fig5b_checked.action]
    exact fig5b_action
  obtain ⟨i,g⟩ := g
  cases g with
  | h => exact controlled_site i .h _ Hadamard (fun _ => rfl) (h_exact fast)
  | p => exact hp i
  | pd =>
    change Implements _ (gate (inverse (W:=W) ⟨i,.p⟩))
    rw [gate_inverse]
    exact (hp i).back
  | t => exact controlled_t _ _
  | td =>
    change Implements _ (gate (inverse (W:=W) ⟨i,.t⟩))
    rw [gate_inverse]
    exact (controlled_t i (a Nat.zero_lt_one)).back
  | cx j => exact controlled_cx j.val i j.property _ (cx_exact fast)

theorem assemble_correct (fast : Bool) (w : List (Instr W)) (a : 0 < (bill w).t → A) :
    Implements (assemble fast w a) (value w) ∧
    Budget (assemble fast w a) (charges fast (bill w)) (stages fast (bill w)) := by
  induction w with
  | nil =>
    refine ⟨Implements.empty,by intro l hl; contradiction,?_,?_⟩ <;> cases fast <;> rfl
  | cons g w ih =>
    rw [assemble,product_cons,bill,charges_plus,stages_plus]
    exact ⟨(replace_correct _ _ _).join (ih _).1,(replace_budget _ _ _).join (ih _).2⟩

/-- Both resource profiles and the physical execution on every clean state. -/
theorem program_correct (fast : Bool) (w : List (Instr W)) :
    let ls := program fast w
    Budget ls (charges fast (bill w)) (stages fast (bill w)) ∧
    IsUnitaryCircuit (compile ls.flatten) ∧ QueryCount (compile ls.flatten) = 0 ∧
    ∀ ψ : State W, Run 1 (compile ls.flatten) (load ψ) = load (ideal (value w) ψ) := by
  have h := assemble_correct fast w
    (fun h => (⟨0,by simp [workspace,h.ne']⟩ : Fin (workspace (bill w))))
  have hq := compile_ok (program fast w).flatten
  exact ⟨h.2,hq.1,hq.2.1,h.1.run⟩

/-- The displayed matrix of §6.3 holds exactly on the gate-count schedule. -/
theorem matrix_cost (w : List (Instr W)) :
    bill (program false w).flatten = gateCost (bill w) ∧
    Implements (program false w) (value w) :=
  ⟨(program_correct false w).1.cost,(assemble_correct false w _).1⟩

/-- The T-depth estimate of §6.3, with equality for the serial composition
of the faster controlled letters. -/
theorem stages_cost (w : List (Instr W)) :
    tdepth (program true w) = stageCost (bill w) ∧
    Implements (program true w) (value w) :=
  ⟨(program_correct true w).1.stages,(assemble_correct true w _).1⟩

end QatlibQuantumCircuits.DepthOpt12.Control
