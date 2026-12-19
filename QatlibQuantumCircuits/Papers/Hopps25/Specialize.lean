module

public import QatlibQuantumCircuits.Papers.Hopps25.DoublePulse
public import QatlibQuantumCircuits.Papers.Hopps25.Uniform

/-!
# Fixed-angle equivalence and table optimality

A zero specialization eliminates a required rotation as a unitary. A
solver required to expose the same parity still needs two CNOTs.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Control

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

def instanceWord : Word Q Unit := [.cx a,.hole 1 (),.cx a]

theorem realizes_pulse : pulse.Realizes instanceWord := by
  refine ⟨compute_uncompute.1,compute_uncompute.2.1,?_⟩
  simp only [instanceWord,pulse,records,mul_one,xor_row]
  exact List.Perm.refl _

theorem specialized (ψ : QState (Reg 2)) :
    Run 1 (program instanceWord (fun _ => 0) (fun _ => 0)) ψ = ψ := by
  funext y
  have h := realizes_pulse.action rfl (fun _ => 0) (fun _ => 0) ψ (encode y)
  simpa [pulse,phaseSum,evalTerms,weight,phaseBit] using h

theorem retained_table :
    (∀ w, pulse.Realizes w → 2 ≤ (cnotList w).length) ∧
    (cnotList instanceWord).length = 2 ∧
    ∀ ψ, Run 1 (program instanceWord (fun _ => 0) (fun _ => 0)) ψ =
      Run 1 (program ([] : Word Q Unit) (fun _ => 0) (fun _ => 0)) ψ := by
  refine ⟨fun w hw => count_lower ((accepts_iff ..).mpr ⟨w,rfl,hw⟩),rfl,?_⟩
  exact fun ψ => specialized ψ

end QatlibQuantumCircuits.Hopps25.Control
