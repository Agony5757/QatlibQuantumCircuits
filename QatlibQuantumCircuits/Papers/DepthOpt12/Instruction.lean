module

public import QatlibQuantumCircuits.Papers.ExactCT14.WireLift
public import QatlibQuantumCircuits.Papers.DepthOpt12.LayerSearch
import Mathlib.Tactic.DeriveFintype

/-!
# The inversion-closed instruction set of §2

A primitive has one target. CNOT also has a distinct control. Its two-amplitude
matrices are lifted to the whole Boolean register by the same wire operation
used in exact synthesis. In particular two gates with disjoint wire sets
commute as complex unitaries, not just as classical bit functions.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix ExactCT14.CT Qatlib.Foundations.PureStateMath

/-- The six types of primitive instruction, with a separate type for controls. -/
inductive Op (α : Type*) where
  | h | p | pd | t | td | cx (i : α)
  deriving Fintype, DecidableEq

variable {α : Type*} {W : Type*}

/-- The inverse primitive does not change any of its wires. -/
def Op.dagger : Op α → Op α
  | .h => .h
  | .p => .pd
  | .pd => .p
  | .t => .td
  | .td => .t
  | .cx i => .cx i

/-- Conditional matrix at fixed control values. -/
def Op.mat (x : α → Bool) : Op α → Matrix Bool Bool ℂ
  | .h => Hadamard
  | .p => S
  | .pd => Sᴴ
  | .t => T
  | .td => Tᴴ
  | .cx i => controlledX (x i)

theorem Op.inverse (g : Op α) (x : α → Bool) : g.dagger.mat x = (g.mat x)ᴴ := by
  cases g with
  | cx i =>
    simp only [dagger,mat,controlledX]
    split
    · exact (permMatrix_conjTranspose (σ:=Bool.not) (by intro b; simp)).symm
    · simp
  | _ => simp [dagger,mat,hadamard_conjTranspose]

private theorem adj_unitary (U : Matrix Bool Bool ℂ) (h : U ∈ unitaryGroup Bool ℂ) :
    Uᴴ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_conjTranspose]
  exact mem_unitaryGroup_iff.mp h

theorem Op.unitary (g : Op α) (x : α → Bool) : g.mat x ∈ unitaryGroup Bool ℂ := by
  cases g with
  | h => exact hadamard_unitary
  | p => exact Prim.unitary x .s
  | t => exact Prim.unitary x .t
  | pd => exact adj_unitary _ (Prim.unitary x .s)
  | td => exact adj_unitary _ (Prim.unitary x .t)
  | cx i => exact Prim.unitary x (.cx i)

/-- The target is omitted from the type of possible controls. -/
abbrev Instr (W : Type*) := (t : W) × Op {i : W // i ≠ t}

abbrev Register (W : Type*) := W → Bool

def inverse (g : Instr W) : Instr W := ⟨g.1,g.2.dagger⟩

def localMat (g : Instr W) (x : Register W) : Matrix Bool Bool ℂ :=
  g.2.mat (fun i => x i.val)

variable [DecidableEq W]

/-- Control and target footprint. -/
def footprint (g : Instr W) : Finset W := insert g.1 (match g.2 with
  | .cx i => {i.val}
  | _ => ∅)

theorem target_mem (g : Instr W) : g.1 ∈ footprint g := Finset.mem_insert_self _ _

theorem inverse_footprint (g : Instr W) : footprint (inverse g) = footprint g := by
  obtain ⟨t,g⟩ := g
  cases g <;> rfl

/-- One target coordinate in the entire register. -/
def target (t : W) : Wire (Register W) where
  get x := x t
  set x b := Function.update x t b
  read_write := by intros; simp
  write_read := by intros; simp
  overwrite := by intros; simp

theorem local_target (g : Instr W) (x : Register W) (b : Bool) :
    localMat g ((target g.1).set x b) = localMat g x := by
  have e : (fun i : {i : W // i ≠ g.1} => Function.update x g.1 b i.val) =
      fun i => x i.val := funext fun i => Function.update_of_ne i.property _ _
  exact congrArg (fun z => g.2.mat z) e

theorem local_other (g : Instr W) (x : Register W) (b : Bool)
    {i : W} (hi : i ∉ footprint g) :
    localMat g (Function.update x i b) = localMat g x := by
  obtain ⟨t,g⟩ := g
  cases g with
  | cx j =>
    have h : j.val ≠ i := by
      intro e
      subst i
      simp [footprint] at hi
    simp [localMat,Op.mat,h]
  | _ => rfl

variable [Fintype W]

/-- Unitary action of one instruction on its whole register. -/
def gate (g : Instr W) : unitaryGroup (Register W) ℂ :=
  ⟨(target g.1).lift (localMat g),
    Wire.unitary _ _ (local_target g) (fun _ => Op.unitary _ _)⟩

theorem gate_inverse (g : Instr W) : gate (inverse g) = (gate g)⁻¹ := by
  apply Subtype.ext
  change (target g.1).lift (localMat (inverse g)) = ((target g.1).lift (localMat g))ᴴ
  rw [Wire.adjoint _ _ (local_target g)]
  apply congrArg (fun f => (target g.1).lift f)
  funext x
  exact Op.inverse g.2 (fun i => x i.val)

/-- On arbitrary amplitudes, only the input bit at the target varies in the sum. -/
theorem gate_at (g : Instr W) (ψ : QState (Register W)) (x : Register W) :
    ApplyGate (gate g).val ψ x =
      ∑ b : Bool, localMat g x (x g.1) b * ψ (Function.update x g.1 b) :=
  Wire.apply _ _ _ _

/-- Disjoint-support commutation used by scheduling. -/
theorem disjoint_commute (g h : Instr W) (hd : Disjoint (footprint g) (footprint h)) :
    Commute (gate g) (gate h) := by
  have hg := Finset.disjoint_left.mp hd (target_mem g)
  have hh := Finset.disjoint_left.mp hd.symm (target_mem h)
  have hne : g.1 ≠ h.1 := by intro e; apply hg; rw [e]; exact target_mem _
  apply Subtype.ext
  change (gate g).val * (gate h).val = (gate h).val * (gate g).val
  apply Matrix.mulVec_injective
  funext ψ x
  rw [← mulVec_mulVec,← mulVec_mulVec]
  change ApplyGate _ (ApplyGate _ ψ) x = ApplyGate _ (ApplyGate _ ψ) x
  simp only [gate_at,local_other _ _ _ hg,local_other _ _ _ hh,
    Function.update_of_ne hne,Function.update_of_ne (Ne.symm hne),Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
    rw [Function.update_comm hne,mul_left_comm]

/-- Concrete device for the critical-path theorems. -/
def device (W : Type*) [DecidableEq W] [Fintype W] :
    Device (Instr W) W (unitaryGroup (Register W) ℂ) :=
  ⟨footprint,gate,fun g => ⟨_,target_mem g⟩,disjoint_commute⟩

end QatlibQuantumCircuits.DepthOpt12.Hardware
