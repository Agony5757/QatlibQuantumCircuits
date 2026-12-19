module

public import QatlibQuantumCircuits.Papers.DepthOpt12.FourBitMaps
public import QatlibQuantumCircuits.Papers.DepthOpt12.MergePhases
public import QatlibQuantumCircuits.Papers.DepthOpt12.ReverseLayers

/-!
# An explicit one-stage full adder with four clean work bits

The last example in §6.4 gives no diagram. The word below is obtained
from the two paid layers of Figure 11 by computing and then undoing a
second register of parities. Both Hadamards stay on the data register.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Figures.Adder

open Hardware Duplicate Check Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

def initial : Word 4 := [cx 2 3 (by decide),⟨3,.h⟩]

def firstPhase : Word 4 := [⟨0,.t⟩,⟨1,.t⟩,⟨2,.t⟩,⟨3,.td⟩]

def between : Word 4 :=
  [cx 2 3 (by decide),cx 0 1 (by decide),cx 1 2 (by decide),
   cx 3 0 (by decide),cx 2 3 (by decide),cx 0 1 (by decide)]

def secondPhase : Word 4 := [⟨0,.td⟩,⟨1,.td⟩,⟨2,.td⟩,⟨3,.t⟩]

def terminal : Word 4 :=
  [⟨3,.h⟩,cx 3 0 (by decide),⟨3,.p⟩,cx 2 3 (by decide),cx 0 1 (by decide)]

theorem split11 : fig11.phases.flatten =
    terminal ++ (secondPhase ++ between ++ firstPhase) ++ initial := rfl

theorem parities : ClassicalWord between :=
  (cx_classical 2 3 (by decide)).join ((cx_classical 0 1 (by decide)).join
    ((cx_classical 1 2 (by decide)).join ((cx_classical 3 0 (by decide)).join
      ((cx_classical 2 3 (by decide)).join (cx_classical 0 1 (by decide))))))

theorem first_paid : Diagonal firstPhase :=
  (t_diagonal 0).join ((t_diagonal 1).join ((t_diagonal 2).join (td_diagonal 3)))

theorem second_paid : Diagonal secondPhase :=
  (td_diagonal 0).join ((td_diagonal 1).join ((td_diagonal 2).join (t_diagonal 3)))

def serial (w : List (Instr (Ports 4))) := w.map fun g => [g]

def wide : Layers (Ports 4) :=
  serial (terminal.map (place left) ++ between.map (place left) ++ dagger (prepare between)) ++
  [together secondPhase firstPhase] ++ serial (prepare between ++ initial.map (place left))

theorem serial_legal (w : List (Instr (Ports 4))) : Legal (serial w) := by
  intro l hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨by simp,by simp⟩

/-- Every paid gate is in the single simultaneous eight-wire layer. -/
theorem one_stage : Budget wide ⟨2,1,30,8⟩ 1 := by
  refine ⟨legal_append (legal_append (serial_legal _) ?_) (serial_legal _),
    by decide +kernel,by decide +kernel⟩
  intro l hl
  have he := List.mem_singleton.mp hl
  subst l
  change _ ≠ [] ∧ (together secondPhase firstPhase).Pairwise
    (fun g h => Disjoint (footprint g) (footprint h))
  decide +kernel

theorem expanded : wide.flatten =
    terminal.map (place left) ++ merged secondPhase between firstPhase ++
    initial.map (place left) := by
  rfl

/-- The four additional wires return to zero for every superposition. -/
theorem simulate (ψ : QState (Reg 4)) :
    Run 1 (compile wide.flatten) (pad ψ) = pad (ApplyGate (matrix fig11) ψ) := by
  rw [run_value,expanded,matrix,← fig11_checked.action,split11]
  change run _ _ = pad (run _ _)
  rw [Duplicate.run_append,Duplicate.run_append,run_pad,merge_correct second_paid parities first_paid,
    run_pad,Duplicate.run_append,Duplicate.run_append]
  simp only [Duplicate.run_append]

theorem full_adder (x : Reg 4) :
    Run 1 (compile wide.flatten) (pad (Ket x)) = pad (Ket (adder x)) := by
  rw [simulate,adder_action.basis x rfl]

end QatlibQuantumCircuits.DepthOpt12.Figures.Adder
