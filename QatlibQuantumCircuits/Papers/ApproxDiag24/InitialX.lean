module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Program
public import QatlibQuantumCircuits.Papers.CnotHoles23.Fork

/-!
# The leading X in Algorithm 6

Any suffix of CNOTs and diagonal one-wire rotations fixes the zero
basis label up to phase. A single leading bit flip therefore defeats
diagonality, independently of the chosen path or angles.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Literal

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

variable {n : ℕ} {H : Type*}

def leading (t : Fin n) (w : Word (Fin n) H) (δ θ : H → ℝ) : Circuit (Reg n) :=
  Step.gate (physicalGate t Fork.flip) :: Hopps25.program w δ θ

theorem flip (i : Fin n) (ψ : Amplitudes (Fin n)) (x : Bits (Fin n)) :
    localAction i Fork.flip ψ x = ψ (Function.update x i (x i + 1)) :=
  applyGate_permMatrix (σ:=fun b : F => b+1)
    (by intro b; exact (show ∀ c : F, c+1+1=c by decide) b)
    (fun b => ψ (Function.update x i b)) (x i)

def input (n : ℕ) : QState (Reg n) := Ket (0 : Bits (Fin n)) ∘ encode

theorem zero_amplitude (t : Fin n) (w : Word (Fin n) H) (δ θ : H → ℝ) :
    Run 1 (leading t w δ θ) (input n) (decode 0) = 0 := by
  rw [leading,run_gate]
  have h := Hopps25.physical_phase w δ θ (ApplyGate (physicalGate t Fork.flip) (input n)) 0
  rw [Matrix.mulVec_zero,input,on_logical_wire,Function.comp_apply,encode_decode,flip] at h
  have hn : Function.update (0 : Bits (Fin n)) t ((0 : Bits (Fin n)) t + 1) ≠ 0 := by
    intro he
    have hm := congrFun he t
    simp at hm
  rw [show Ket (0 : Bits (Fin n)) (Function.update 0 t ((0 : Bits (Fin n)) t + 1)) = 0 by
    rw [ket_apply]; split <;> first | rfl | contradiction,mul_zero] at h
  rw [input,on_logical_wire]
  exact h

theorem not_diagonal (t : Fin n) (w : Word (Fin n) H) (δ θ : H → ℝ) (f : Angles (Fin n)) :
    ¬ ∀ ψ y, Run 1 (leading t w δ θ) ψ y = phase (f (encode y)) * ψ y := by
  intro h
  have hz := zero_amplitude t w δ θ
  rw [h] at hz
  have hv : input n (decode 0) = 1 := by simp [input]
  rw [hv,mul_one] at hz
  exact Complex.exp_ne_zero _ hz

end QatlibQuantumCircuits.ApproxDiag24.Literal
