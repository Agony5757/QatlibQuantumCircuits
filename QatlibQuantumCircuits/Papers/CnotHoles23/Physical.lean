module

public import QatlibQuantumCircuits.Papers.CnotHoles23.TemporalParity
public import QatlibQuantumCircuits.Papers.DepthOpt12.Instruction

/-!
# Executing a reconnected comb on the logical register

CNOTs use the binary-circuit compiler. Each plug is a single-qubit matrix
lifted on its logical wire by the two-dimensional wire semantics. All
temporary labels disappear before the physical run.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit ExactCT14.CT Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

variable {n : ℕ} {H : Type*}

def bitEquiv : Bool ≃ F where
  toFun := bit
  invFun a := decide (a=1)
  left_inv := by decide
  right_inv := by decide

def physicalGate (i : Fin n) (M : Local) : Matrix (Reg n) (Reg n) ℂ :=
  (DepthOpt12.Hardware.target i).lift (fun _ => M.submatrix bitEquiv bitEquiv)

def emit (p : H → Local) : Event (Fin n) H → Circuit (Reg n)
  | .cx g => compile [g]
  | .hole i h => [Step.gate (physicalGate i (p h))]

def physical (p : H → Local) (w : Word (Fin n) H) : Circuit (Reg n) := w.flatMap (emit p)

theorem physical_unitary (i : Fin n) {M : Local} (h : M ∈ unitaryGroup F ℂ) :
    physicalGate i M ∈ unitaryGroup (Reg n) ℂ :=
  Wire.unitary _ _ (by intros; rfl) (fun _ => submatrix_equiv_mem_unitary.mpr h)

theorem encode_update (x : Reg n) (i : Fin n) (b : Bool) :
    encode (Function.update x i b) = Function.update (encode x) i (bitEquiv b) := by
  funext j
  by_cases e : j=i <;> simp [encode,bitEquiv,e]

theorem on_logical_wire (i : Fin n) (M : Local) (ψ : Amplitudes (Fin n)) :
    ApplyGate (physicalGate i M) (ψ ∘ encode) = localAction i M ψ ∘ encode := by
  funext x
  rw [physicalGate,Wire.apply,Function.comp_apply,localAction,← bitEquiv.sum_comp]
  change (∑ b, M (bitEquiv (x i)) (bitEquiv b) * ψ (encode (Function.update x i b))) = _
  simp only [encode_update]
  rfl

theorem on_cnot (g : Cnot (Fin n)) (ψ : Amplitudes (Fin n)) :
    Run 1 (compile [g]) (ψ ∘ encode) = (ψ ∘ toggle g) ∘ encode := by
  funext x
  have h := congrFun (congrFun (compiled_block_eq [g]) ψ) (encode x)
  simp only [compiledBlock,decode_encode,blockAction,List.reverse_singleton] at h
  rw [show circuitParity [g] = g.parity by simp [circuitParity],Cnot.parity_mulVec] at h
  exact h

theorem emit_run (p : H → Local) (a : Event (Fin n) H) (ψ : Amplitudes (Fin n)) :
    Run 1 (emit p a) (ψ ∘ encode) = step p ψ a ∘ encode := by
  cases a with
  | cx g => exact on_cnot _ _
  | hole i h => rw [emit,run_gate,run_nil,on_logical_wire]; rfl

theorem physical_run (p : H → Local) (w : Word (Fin n) H) (ψ : Amplitudes (Fin n)) :
    Run 1 (physical p w) (ψ ∘ encode) = play p w ψ ∘ encode := by
  induction w generalizing ψ with
  | nil => rfl
  | cons a w ih =>
    change Run 1 (emit p a ++ physical p w) _ = _
    rw [run_append,emit_run,ih]
    rfl

theorem physical_cost (p : H → Local) (hp : ∀ h, p h ∈ unitaryGroup F ℂ)
    (w : Word (Fin n) H) : IsUnitaryCircuit (physical p w) ∧ QueryCount (physical p w) = 0 ∧
    GateCount (physical p w) = (cnotList w).length + (cuts w).length := by
  rw [size_split]
  induction w with
  | nil => simp [physical]
  | cons a w ih =>
    change IsUnitaryCircuit (emit p a ++ physical p w) ∧
      QueryCount (emit p a ++ physical p w) = 0 ∧ GateCount (emit p a ++ physical p w) = _
    rw [isUnitaryCircuit_append,queryCount_append,gateCount_append,ih.2.1,ih.2.2,List.length_cons]
    cases a with
    | cx g =>
      obtain ⟨h₁,h₂,h₃,_⟩ := resources [g]
      simp [emit,h₁,h₂,h₃,ih.1,Nat.add_comm]
    | hole i h => simp [emit,physical_unitary i (hp h),ih.1,Nat.add_comm]

/-- Equality of the compiled operators for all assignments to the holes,
including nonunitary substitutions. -/
theorem physical_eq {u v : Word (Fin n) H} (p : H → Local) (h : play p u = play p v) :
    Denote 1 (physical p u) = Denote 1 (physical p v) := by
  apply Matrix.mulVec_injective
  funext ψ
  change ApplyGate _ ψ = ApplyGate _ ψ
  rw [← run_denote,← run_denote]
  have e : (ψ ∘ decode) ∘ encode = ψ := by funext x; simp
  have a := physical_run p u (ψ ∘ decode)
  have b := physical_run p v (ψ ∘ decode)
  rw [e,h] at a
  rw [e] at b
  exact a.trans b.symm

theorem global_implementation [Fintype H] [DecidableEq H] {u v : Word (Fin n) H}
    (hu : Once u) (hv : Once v) (hn : ∀ h, h ∈ names u ↔ h ∈ names v)
    (hf : finish 1 u = finish 1 v)
    (hp : circuitParity (temporal 1 u) = circuitParity (temporal 1 v))
    (p : H → Local) (ψ : QState (Reg n)) :
    Run 1 (physical p u) ψ = Run 1 (physical p v) ψ := by
  rw [run_denote,run_denote,physical_eq p (replace_temporal hu hv hn hf hp p)]

end QatlibQuantumCircuits.CnotHoles23
